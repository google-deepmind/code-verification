/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistory
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Chain::send_key` (`LibsignalBinary.Proofs.Spqr.ChainSend`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_send_key_sym_ok` for
`spqrChainSendKeySym` (`Chain::send_key(&mut self @ x0, epoch @ x1, sret @ x8)`) via
ProofLib V5 (`ProofLib.Arm64.V5`, Tier 0 `MidProg` `wpProgCall`) over
`GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ChainSend
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt CallSig)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Error ChainEpochDirection ChainEpoch Chain ChainResult EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainSendKeySym SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainSendKeyAtom nextKeyInternalAtom hkdfToSliceAtom sliceConcatAtom cst32Off0Atom SpqrChainPlacement
  SpqrChainCodeCtx hkdfToSliceCallSpec sliceConcat2CallSpec vecDequeChainEpochOwn_eq_exists_cap
  add_ofNat_bound addr_add_nat_add SendKeyResultOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec dealloc_no_refund_ok ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.KeyHistory (nextKeyInternalSpec next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (
  ChainSendKeyValid chainSendKeyExcept chainSendKeyPhysCost chainSendKeySlotsCost chainSendKeySpec
  length_clearSendNextPrefix sendKey_target_link_eq mvn_add_epochIdx pack_sendKey_err_decreased
  pack_sendKey_err_oor split_bytes32_as_u128x2 pack_sendKey_ok VecDequeAt vecDequeWithCap_eq_exists_at
  pack_vecDequeOwn_of_at vecDequeAt_focus_nth vecDeque_pop_front
)
open GeneratedLean.VDec.SpqrV5ChainSendKeyDecomp (
  spqrChainSendKey_cc spqrChainSendKey_ccTable spqrChainSendKey_hints spqrChainSendKey_l1
)
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. V5 Certificate & External Environment Wiring -/

private abbrev sendKeyHints : Arm64AtomHints :=
  { spqrChainSendKey_hints with
    blocks := spqrChainSendKey_hints.blocks.mapIdx fun i h =>
      if i == 28 || i == 29 then { h with insnsLen := 0, dead := true } else h }

private def sendKeyL1 : V4Fn :=
  { spqrChainSendKey_l1 with
    blocks := spqrChainSendKey_l1.blocks.mapIdx fun i b =>
      if i == 28 || i == 29 then { params := [], ops := [], term := .unreachable } else b }

private def sendKeyL2 : V4Fn := raiseFn .erased sendKeyL1 L2Hints.default
private theorem sendKeyL1_atom_ok : checkArm64Atom chainSendKeyAtom spqrChainSendKey_ccTable sendKeyHints sendKeyL1 = true := by decide +kernel
private theorem sendKeyL1_no_tls : fnUsesTlsBase sendKeyL1 = false := by decide

private theorem sendKey_live_veneers {pl : LinkPlacement} (hpl : SpqrChainPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded chainSendKeyAtom sendKeyHints pl := by
  have hrel : chainSendKeyAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if sendKeyHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4))
        then r.offset ∈ [0xf4, 0x108, 0x11c, 0x130, 0x1b0, 0x1c0, 0x1cc] else true else true) = true := by decide
  apply atomLiveVeneersLoaded_of_relocs; intro r hr hk ⟨b, hb, hnd, hlo, hhi⟩
  have hall := List.all_eq_true.mp hrel r hr
  have hk_b : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
  have hlive_b : sendKeyHints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk_b, hlive_b, ↓reduceIte, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hall with h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_send_dealloc1
  · exact hpl.ven_send_dealloc2
  · exact hpl.ven_send_dealloc3
  · exact hpl.ven_send_dealloc4
  · exact hpl.ven_send_nki
  · exact hpl.ven_send_shim
  · exact hpl.ven_send_alloc

private abbrev ofAbiGpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (writeCallConvLocs {} (aapcs64CallConv nArgs nRets 0 0 false).argLocs (xs.map (.int .w64))))
    (fun xs rs => abi.post
      (writeCallConvLocs {} (aapcs64CallConv nArgs nRets 0 0 false).argLocs (xs.map (.int .w64)))
      (writeCallConvLocs {} (aapcs64CallConv nArgs nRets 0 0 false).retLocs (rs.map (.int .w64))))

private def sendKeySymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustDeallocSym | 1 => pl.atomAddr nextKeyInternalAtom.id | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocSym | 6 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6option13expect_failed"
  | 10 => pl.atomAddr chainSendKeyAtom.id
  | s => match sendKeyHints.syms.find? (fun d => d.sym == s) with | some d => pl.resolveTarget d.target d.addend | none => 0#64

private def sendKeyStackOf (cs hs as_ fs : Nat) : SymId → Nat
  | 0 => fs | 1 => 176 + cs + hs + fs | 2 => 0 | 3 => as_ | 10 => sendKeyHints.frameSize + (176 + cs + hs + as_ + fs) | _ => 0

private def sendKeyExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (cs hs as_ fs : Nat) : Arm64EnvCtx where
  symAddr := sendKeySymAddr pl
  callConvs := spqrChainSendKey_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym cc sp =>
    (sym = 0 ∧ cc = 1 ∧ ∃ ptr req pa sa, sp = ofAbiGpr 1 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa fs)) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ outPtr nPtr cPtr nxt ctr pa sa, sp = ofAbiGpr 2 4 0 (nextKeyInternalSpec F m.Heap outPtr nPtr cPtr nxt ctr pa sa cs hs fs)) ∨
    (sym = 2 ∧ cc = 3 ∧ sp = ofAbiGpr 3 0 0 rustNoAllocShimSpec) ∨
    (sym = 3 ∧ cc = 4 ∧ ∃ pa sa, sp = ofAbiGpr 4 2 1 (rdlAllocSpec m.Heap m.Block pa sa as_))

private def sendKeyProg : MidProg :=
  MidProg.add MidProg.empty 10 { fn := sendKeyL2, cc := 0, abPred := FrameChunksAbLayout sendKeyHints.frameSize sendKeyHints.chunks }

private abbrev sendKeyPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (pa sa cs hs as_ fs : Nat) : SepProp :=
  (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch pa sa cs hs as_ fs).post {} {}

private def sendKeyV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (pa sa cs hs as_ fs : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 epoch] ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      ChainSendKeyValid ch epoch ∧ chainSendKeyPhysCost ch epoch ≤ pa ∧ chainSendKeySlotsCost ch epoch ≤ sa⌝ ∗
    ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap pa sa
  post := fun _ _ => sendKeyPost F m selfPtr sretPtr ch epoch pa sa cs hs as_ fs

/-! ## 2. Separation-Logic, Call & Layout Helpers -/

private structure SendKeyEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  F : ShaState → List (BitVec 8) → ShaState
  m : MallocngIface onExit pl
  selfPtr : BitVec 64
  sretPtr : BitVec 64
  ch : Chain
  epoch : BitVec 64
  pa : Nat
  sa : Nat
  cs : Nat
  hs : Nat
  as_ : Nat
  fs : Nat
  ab : AllocaId → BitVec 64
  padSelf : List (BitVec 8)
  sretBs : List (BitVec 8)
  hab_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64
  hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64
  hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64
  hpadSelf : padSelf.length = 4
  hsretBs : sretBs.length = 40

private abbrev SendKeyEnv.ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) : MidBlockCtx arm64V4Arch .erased where
  prog := sendKeyProg; ext := sendKeyExt E.F E.m E.cs E.hs E.as_ E.fs; cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o; fn := sendKeyL2; ab := E.ab
  post := fun _ => |==> (midAllocaRes arm64V4Arch.logic sendKeyL2.allocas E.ab ∗
    sendKeyPost E.F E.m E.selfPtr E.sretPtr E.ch E.epoch E.pa E.sa E.cs E.hs E.as_ E.fs)

private abbrev SendKeyEnv.wpOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) :=
  ProofLib.V4.wpOps (progArch arm64V4Arch .erased sendKeyProg (sendKeyExt E.F E.m E.cs E.hs E.as_ E.fs) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (sendKeyExt E.F E.m E.cs E.hs E.as_ E.fs) { tlsBase := 0#64 } E.ab (fun o _ => onExit o)

private abbrev ChainTailFields (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ch : Chain) (padSelf : List (BitVec 8)) : SepProp :=
  SpqrByteVecOwn block (selfPtr + 0x20#64) .full ch.nextRoot ∗ ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
  ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗ ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗ ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (selfPtr + 0x54#64) .full padSelf

private abbrev VecDequeHdr (hdrPtr bufPtr : BitVec 64) (cap head len : Nat) : SepProp :=
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 len)

private abbrev vBufAt (block : BitVec 64 → Nat → SepProp) (cp : Nat) (bp : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cp = 0 then emp else ptsTo bp .full bs ∗ ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cp - bs.length) ∗ block bp cp

private abbrev EpochFields (p : BitVec 64) (e : ChainEpoch) (padS padR : List (BitVec 8))
    (c0 c1 c2 c3 : Nat) (p0 p1 p2 p3 : BitVec 64) : SepProp :=
  ptsToU64 p .full (BitVec.ofNat 64 c0) ∗ ptsToU64 (p + 8#64) .full p0 ∗
  ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 e.send.next.length) ∗
  ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (p + 0x20#64) .full p1 ∗
  ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 e.send.prev.data.length) ∗
  ptsToU32 (p + 0x30#64) .full e.send.ctr ∗ ptsTo (p + 0x34#64) .full padS ∗
  ptsToU64 (p + 0x38#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (p + 0x40#64) .full p2 ∗
  ptsToU64 (p + 0x48#64) .full (BitVec.ofNat 64 e.recv.next.length) ∗
  ptsToU64 (p + 0x50#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (p + 0x58#64) .full p3 ∗
  ptsToU64 (p + 0x60#64) .full (BitVec.ofNat 64 e.recv.prev.data.length) ∗
  ptsToU32 (p + 0x68#64) .full e.recv.ctr ∗ ptsTo (p + 0x6c#64) .full padR

private theorem uninit_of_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs

private theorem ptsToU64_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := uninit_of_ptsTo (by simp)

private theorem bupd_pair {P1 P2 Q1 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj Q1 Q2)

private theorem sepExists_sepConj_elim_l {α : Sort _} {Φ : α → SepProp} {F Q : SepProp} (h : ∀ x, (Φ x ∗ F) ⊢ Q) :
    ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem writeCallConv_4_0 (a b c d : BitVec 64) :
    writeCallConvLocs {} (aapcs64CallConv 4 0 0 0 false).argLocs ([a, b, c, d].map (.int .w64)) =
      { ({} : AtomSep.MachineRegs) with x0 := a, x1 := b, x2 := c, x3 := d } := rfl
private theorem writeCallConv_2_1_arg (a b : BitVec 64) :
    writeCallConvLocs {} (aapcs64CallConv 2 1 0 0 false).argLocs ([a, b].map (.int .w64)) =
      { ({} : AtomSep.MachineRegs) with x0 := a, x1 := b } := rfl
private theorem writeCallConv_2_1_ret (r : BitVec 64) :
    writeCallConvLocs {} (aapcs64CallConv 2 1 0 0 false).retLocs ([r].map (.int .w64)) =
      { ({} : AtomSep.MachineRegs) with x0 := r } := rfl

private theorem mul112_ofNat (n : Nat) : BitVec.ofNat 64 n * 112#64 = BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

private theorem ring_add_wrap (head off cap : Nat) (h1 : head + off < 2 * cap) (h2 : cap < 2 ^ 63) :
    BitVec.ofNat 64 head + BitVec.ofNat 64 off -
      (if (BitVec.ofNat 64 head + BitVec.ofNat 64 off).ult (BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap) =
    BitVec.ofNat 64 (if head + off < cap then head + off else head + off - cap) := by
  rw [show BitVec.ofNat 64 head + BitVec.ofNat 64 off = BitVec.ofNat 64 (head + off) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
  by_cases hlt : head + off < cap
  · simp [hlt, show (BitVec.ofNat 64 (head + off)).ult (BitVec.ofNat 64 cap) = true by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq]; simp [BitVec.toNat_ofNat]; omega]
  · simp only [hlt, show (BitVec.ofNat 64 (head + off)).ult (BitVec.ofNat 64 cap) = false by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; simp [BitVec.toNat_ofNat]; omega, ↓reduceIte, Bool.false_eq_true]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega

private theorem pack_chain_own (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ch : Chain) (padSelf : List (BitVec 8)) (hself : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hpad : padSelf.length = 4) :
    (VecDequeChainEpochOwn block selfPtr .full ch.links ∗ ChainTailFields block selfPtr ch padSelf) ⊢ ChainOwn block selfPtr .full ch := by
  unfold ChainOwn; apply Entails.trans _ (sepExists_intro _ padSelf)
  exact Entails.trans (by dsimp only [ChainTailFields]; sep_perm) (pure_sepConj_intro_left ⟨hself, hpad⟩ Entails.rfl)

private theorem pack_epoch_uninit (p : BitVec 64) (e : ChainEpoch) (padS padR : List (BitVec 8))
    (c0 c1 c2 c3 : Nat) (p0 p1 p2 p3 : BitVec 64) (hpS : padS.length = 4) (hpR : padR.length = 4) :
    EpochFields p e padS padR c0 c1 c2 c3 p0 p1 p2 p3 ⊢ |==> ptsToUninit p 112 := by
  have hv24 : ∀ (q ptr : BitVec 64) (c l : Nat), (ptsToU64 q .full (BitVec.ofNat 64 c) ∗ ptsToU64 (q + 8#64) .full ptr ∗
      ptsToU64 (q + 0x10#64) .full (BitVec.ofNat 64 l)) ⊢ |==> ptsToUninit q 24 := fun q ptr c l => by
    rw [show (ptsToU64 q .full (BitVec.ofNat 64 c) ∗ ptsToU64 (q + 8#64) .full ptr ∗ ptsToU64 (q + 0x10#64) .full (BitVec.ofNat 64 l)) =
        ptsTo q .full (leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 l)) by
      rw [List.append_assoc, ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 c)).length = 8#64 from rfl,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 ptr).length = 8#64 from rfl, addr_add_nat_add q 8 8]; rfl]
    exact uninit_of_ptsTo (by simp)
  have hu8 : ∀ (q : BitVec 64) (c : BitVec 32) (pad : List (BitVec 8)), pad.length = 4 →
      (ptsToU32 q .full c ∗ ptsTo (q + 4#64) .full pad) ⊢ |==> ptsToUninit q 8 := fun q c pad hp => by
    rw [show (ptsToU32 q .full c ∗ ptsTo (q + 4#64) .full pad) = ptsTo q .full (leBytes32 c ++ pad) by
      rw [ptsTo_append (by simp [hp]), show BitVec.ofNat 64 (leBytes32 c).length = 4#64 from rfl]; rfl]
    exact uninit_of_ptsTo (by simp [hp])
  have h0 := hv24 p p0 c0 e.send.next.length
  have h1 := hv24 (p + 0x18#64) p1 c1 e.send.prev.data.length; rw [addr_add_nat_add p 24 8, addr_add_nat_add p 24 16] at h1
  have h2 := hv24 (p + 0x38#64) p2 c2 e.recv.next.length; rw [addr_add_nat_add p 56 8, addr_add_nat_add p 56 16] at h2
  have h3 := hv24 (p + 0x50#64) p3 c3 e.recv.prev.data.length; rw [addr_add_nat_add p 80 8, addr_add_nat_add p 80 16] at h3
  have hs := hu8 (p + 0x30#64) e.send.ctr padS hpS; rw [addr_add_nat_add p 48 4] at hs
  have hr := hu8 (p + 0x68#64) e.recv.ctr padR hpR; rw [addr_add_nat_add p 104 4] at hr
  refine Entails.trans (by dsimp only [EpochFields]; sep_perm)
    (Entails.trans (bupd_pair h0 (bupd_pair h1 (bupd_pair hs (bupd_pair h2 (bupd_pair h3 hr))))) (AtomSep.bupd_mono ?_))
  rw [← show (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗ ptsToUninit (p + 0x30#64) 8 ∗
      ptsToUninit (p + 0x38#64) 24 ∗ ptsToUninit (p + 0x50#64) 24 ∗ ptsToUninit (p + 0x68#64) 8) = ptsToUninit p 112 by
    rw [show (112 : Nat) = 24 + (24 + (8 + (24 + (24 + 8)))) by decide, AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega), addr_add_nat_add p 24 24, addr_add_nat_add p 48 8, addr_add_nat_add p 56 24, addr_add_nat_add p 80 24]]
  sep_perm

private theorem drop_vec_buf (block : BitVec 64 → Nat → SepProp) (cp : Nat) (bp : BitVec 64)
    (bs : List (BitVec 8)) (hne : cp ≠ 0) (hle : bs.length ≤ cp) (hlt : cp < 2 ^ 63) :
    vBufAt block cp bp bs ⊢ |==> (ptsToUninit bp cp ∗ block bp cp) := by
  simp only [vBufAt, hne, ite_false]
  refine Entails.trans (AtomSep.sepConj_mono (ptsTo_uninit_of_full bp bs) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [← AtomSep.sepConj_assoc, ← AtomSep.ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

private theorem clear_vec_buf (block : BitVec 64 → Nat → SepProp) (cp : Nat) (bp : BitVec 64)
    (bs : List (BitVec 8)) (hle : bs.length ≤ cp) (hlt : cp < 2 ^ 63) :
    vBufAt block cp bp bs ⊢ |==> (if cp = 0 then emp else ptsToUninit bp cp ∗ block bp cp) := by
  by_cases hc0 : cp = 0
  · subst hc0; simp only [vBufAt, ite_true]; exact AtomSep.bupd_intro _
  · exact Entails.trans (drop_vec_buf block cp bp bs hc0 hle hlt) (AtomSep.bupd_mono (by simp only [hc0, ite_false]; exact Entails.rfl))

private theorem pack_empty_vec_own (block : BitVec 64 → Nat → SepProp) (p bp : BitVec 64) (cp : Nat)
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hlt : cp < 2 ^ 63) (hne : bp ≠ 0#64) (hb : bp.toNat + cp ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cp) ∗ ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 0x10#64) .full 0#64 ∗
      (if cp = 0 then emp else ptsToUninit bp cp ∗ block bp cp)) ⊢ SpqrByteVecOwn block p .full [] := by
  unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ cp); apply Entails.trans _ (sepExists_intro _ bp)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hp, Nat.zero_le _, hlt, hne, hb⟩ Entails.rfl)
  by_cases hc0 : cp = 0
  · subst hc0; simp only [ite_true, List.length_nil]; sep_perm
  · simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; sep_perm

private theorem elim_byte_vec_l {block : BitVec 64 → Nat → SepProp} {q : BitVec 64} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ (c : Nat) (bp : BitVec 64), q.toNat + 0x18 ≤ 2 ^ 64 → bs.length ≤ c → c < 2 ^ 63 → bp ≠ 0#64 → bp.toNat + c ≤ 2 ^ 64 →
      (ptsToU64 q .full (BitVec.ofNat 64 c) ∗ ptsToU64 (q + 8#64) .full bp ∗
       ptsToU64 (q + 0x10#64) .full (BitVec.ofNat 64 bs.length) ∗ vBufAt block c bp bs ∗ R) ⊢ Q) :
    (SpqrByteVecOwn block q .full bs ∗ R) ⊢ Q := by
  unfold SpqrByteVecOwn; simp only [↓reduceIte]
  refine sepExists_sepConj_elim_l fun c => sepExists_sepConj_elim_l fun bp => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hq, hl, hc, hne, hbb⟩ => ?_
  exact Entails.trans (by dsimp only [vBufAt]; sep_perm) (h c bp hq hl hc hne hbb)

private theorem elim_epoch_send_next {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {e : ChainEpoch} {F Q : SepProp}
    (h : ∀ (padS : List (BitVec 8)) (capN : Nat) (bufN : BitVec 64),
      p.toNat + 0x70 ≤ 2 ^ 64 → p.toNat + 0x38 ≤ 2 ^ 64 → padS.length = 4 →
      p.toNat + 0x18 ≤ 2 ^ 64 → e.send.next.length ≤ capN → capN < 2 ^ 63 → bufN ≠ 0#64 → bufN.toNat + capN ≤ 2 ^ 64 →
      (ptsToU64 p .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (p + 8#64) .full bufN ∗
        ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 e.send.next.length) ∗ vBufAt block capN bufN e.send.next ∗
        SpqrByteVecOwn block (p + 0x18#64) .full e.send.prev.data ∗ ptsToU32 (p + 0x30#64) .full e.send.ctr ∗
        ptsTo (p + 0x34#64) .full padS ∗ ChainEpochDirOwn block (p + 0x38#64) .full e.recv ∗ F) ⊢ Q) :
    (ChainEpochOwn block p .full e ∗ F) ⊢ Q := by
  unfold ChainEpochOwn; rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hp => ?_
  rw [show ChainEpochDirOwn block p .full e.send = (∃ₛ pad : List (BitVec 8),
      ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ SpqrByteVecOwn block p .full e.send.next ∗
      SpqrByteVecOwn block (p + 0x18#64) .full e.send.prev.data ∗ ptsToU32 (p + 0x30#64) .full e.send.ctr ∗
      ptsTo (p + 0x34#64) .full pad) by unfold ChainEpochDirOwn; rfl]
  rw [AtomSep.sepConj_assoc]; refine sepExists_sepConj_elim_l fun padS => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hd, hpad⟩ => ?_
  rw [AtomSep.sepConj_assoc]; refine elim_byte_vec_l fun capN bufN hv hle hlt hne hbb => ?_
  exact Entails.trans (by sep_perm) (h padS capN bufN hp hd hpad hv hle hlt hne hbb)

private theorem elim_epoch_all_vecs {block : BitVec 64 → Nat → SepProp} {p : BitVec 64} {e : ChainEpoch} {F Q : SepProp}
    (h : ∀ (padS padR : List (BitVec 8)) (c0 c1 c2 c3 : Nat) (p0 p1 p2 p3 : BitVec 64),
      padS.length = 4 → padR.length = 4 →
      e.send.next.length ≤ c0 → c0 < 2 ^ 63 → p0 ≠ 0#64 → e.send.prev.data.length ≤ c1 → c1 < 2 ^ 63 → p1 ≠ 0#64 →
      e.recv.next.length ≤ c2 → c2 < 2 ^ 63 → p2 ≠ 0#64 → e.recv.prev.data.length ≤ c3 → c3 < 2 ^ 63 → p3 ≠ 0#64 →
      (EpochFields p e padS padR c0 c1 c2 c3 p0 p1 p2 p3 ∗ vBufAt block c0 p0 e.send.next ∗
        vBufAt block c1 p1 e.send.prev.data ∗ vBufAt block c2 p2 e.recv.next ∗ vBufAt block c3 p3 e.recv.prev.data ∗ F) ⊢ Q) :
    (ChainEpochOwn block p .full e ∗ F) ⊢ Q := by
  refine elim_epoch_send_next fun padS c0 p0 _ _ hpS _ hl0 hc0 hp0 _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (p + 0x18#64) .full e.send.prev.data ∗ _) ?_
  refine elim_byte_vec_l fun c1 p1 _ hl1 hc1 hp1 _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ChainEpochDirOwn block (p + 0x38#64) .full e.recv ∗ _) ?_
  unfold ChainEpochDirOwn; refine sepExists_sepConj_elim_l fun padR => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hpR⟩ => ?_
  rw [AtomSep.sepConj_assoc]; refine elim_byte_vec_l fun c2 p2 _ hl2 hc2 hp2 _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (p + 0x38#64 + 0x18#64) .full e.recv.prev.data ∗ _) ?_
  refine elim_byte_vec_l fun c3 p3 _ hl3 hc3 hp3 _ => ?_
  rw [show p + 0x18#64 + 8#64 = p + 0x20#64 from addr_add_nat_add p 24 8, show p + 0x18#64 + 0x10#64 = p + 0x28#64 from addr_add_nat_add p 24 16,
      show p + 0x38#64 + 8#64 = p + 0x40#64 from addr_add_nat_add p 56 8, show p + 0x38#64 + 0x10#64 = p + 0x48#64 from addr_add_nat_add p 56 16,
      show p + 56#64 + 24#64 = p + 0x50#64 from addr_add_nat_add p 56 24, show p + 0x50#64 + 8#64 = p + 0x58#64 from addr_add_nat_add p 80 8,
      show p + 0x50#64 + 0x10#64 = p + 0x60#64 from addr_add_nat_add p 80 16, show p + 56#64 + 48#64 = p + 0x68#64 from addr_add_nat_add p 56 48,
      show p + 56#64 + 52#64 = p + 0x6c#64 from addr_add_nat_add p 56 52]
  exact Entails.trans (by dsimp only [EpochFields]; sep_perm) (h padS padR c0 c1 c2 c3 p0 p1 p2 p3 hpS hpR hl0 hc0 hp0 hl1 hc1 hp1 hl2 hc2 hp2 hl3 hc3 hp3)

private theorem vecDequeAt_focus_full (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head idx : Nat) (links : List ChainEpoch) {link : ChainEpoch} (hget : links[idx]? = some link) :
    let elemIdx := if head + idx < cap then head + idx else head + idx - cap
    let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
    VecDequeAt block hdrPtr bufPtr cap head links ⊢
      ∃ₛ R : SepProp,
        ⌜hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧ head < cap ∧ elemIdx < cap ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64 ∧
          (∀ link' : ChainEpoch, (VecDequeHdr hdrPtr bufPtr cap head links.length ∗ ChainEpochOwn block elemPtr .full link' ∗ R) ⊢
            VecDequeAt block hdrPtr bufPtr cap head (links.set idx link'))⌝ ∗
        ChainEpochOwn block elemPtr .full link ∗ VecDequeHdr hdrPtr bufPtr cap head links.length ∗ R := by
  have hlt : idx < links.length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  unfold VecDequeAt; refine AtomSep.pure_sepConj_elim_left fun ⟨hhdr, hle, hlt63, _, hhd_pos, hbne, hbal, hbbnd⟩ => ?_
  obtain ⟨helem_lt, R, hex, hrep⟩ := vecDequeAt_focus_nth block hdrPtr bufPtr cap head idx links hhdr hle hlt63 (hhd_pos (by omega)) hbne hbal hbbnd hget
  apply Entails.trans _ (sepExists_intro _ R)
  refine pure_sepConj_intro_left ⟨hhdr, hle, hlt63, hhd_pos (by omega), helem_lt, hbne, hbal, hbbnd,
    fun l' => Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (hrep l')⟩ ?_
  exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono hex Entails.rfl) (by dsimp only [VecDequeHdr]; sep_perm))

private theorem vecDequeAt_elim {block : BitVec 64 → Nat → SepProp} {hdrPtr bufPtr : BitVec 64} {cap head : Nat} {links : List ChainEpoch} {F Q : SepProp}
    (h : ∀ (B : SepProp), hdrPtr.toNat + 0x20 ≤ 2 ^ 64 → links.length ≤ cap → cap * 112 < 2 ^ 63 → (cap = 0 → head = 0) → (0 < cap → head < cap) →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + cap * 112 ≤ 2 ^ 64 →
      ((VecDequeHdr hdrPtr bufPtr cap head links.length ∗ B) ⊢ VecDequeAt block hdrPtr bufPtr cap head links) →
      (VecDequeHdr hdrPtr bufPtr cap head links.length ∗ B ∗ F) ⊢ Q) : (VecDequeAt block hdrPtr bufPtr cap head links ∗ F) ⊢ Q := by
  unfold VecDequeAt; rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc,
      ← AtomSep.sepConj_assoc (Q := ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length)),
      ← AtomSep.sepConj_assoc (P := ptsToU64 (hdrPtr + 8#64) .full bufPtr), ← AtomSep.sepConj_assoc (P := ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap))]
  refine Entails.trans (AtomSep.sepConj_mono (by dsimp only [VecDequeHdr]; sep_perm : _ ⊢ VecDequeHdr hdrPtr bufPtr cap head links.length) Entails.rfl)
    (h _ h1 h2 h3 h4 h5 h6 h7 h8 (by unfold VecDequeAt; exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ (by dsimp only [VecDequeHdr]; sep_perm)))

private theorem wpOps_store_bupd {P Q : SepProp} {P' : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hupd : P ⊢ |==> Q)
    (h : Q ⊢ wpOps (progArch arm64V4Arch .erased P' ext cfg onExit) .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased P' ext cfg onExit) .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  let A := progArch arm64V4Arch .erased P' ext cfg onExit
  Entails.trans hupd (Entails.trans (AtomSep.bupd_mono h)
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp A.logic _ (instElimBupdWpOpsStore A ext cfg ab onExit w addrVar valVar rest env k)))

private theorem wpCall0_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) {sym cc nArgs : Nat} (abi : AbiSpec) (xs : List (BitVec 64))
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    (hNone : sendKeyProg.fns sym = none) (hcall : (sendKeyExt E.F E.m E.cs E.hs E.as_ E.fs).calls sym cc (ofAbiGpr cc nArgs 0 abi))
    (hargs : envGetList env argVars = xs.map (.int .w64)) (hlen : xs.length = nArgs)
    (hPre : Pre ⊢ |==> (abi.pre (writeCallConvLocs {} (aapcs64CallConv nArgs 0 0 0 false).argLocs (xs.map (.int .w64))) ∗ Frame))
    (hCont : (abi.post (writeCallConvLocs {} (aapcs64CallConv nArgs 0 0 0 false).argLocs (xs.map (.int .w64))) {} ∗ Frame) ⊢ E.wpOps rest env k) :
    Pre ⊢ E.wpOps (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0_bupd (sym := sym) (cc := cc) (nArgs := nArgs) (xs := xs) (F := Frame)
    (preFn := fun ys => abi.pre (writeCallConvLocs {} (aapcs64CallConv nArgs 0 0 0 false).argLocs (ys.map (.int .w64))))
    (postFn := fun ys rs => abi.post (writeCallConvLocs {} (aapcs64CallConv nArgs 0 0 0 false).argLocs (ys.map (.int .w64)))
      (writeCallConvLocs {} (aapcs64CallConv nArgs 0 0 0 false).retLocs (rs.map (.int .w64))))
    hNone hcall hargs hlen hPre hCont

private theorem wpCall1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) {sym cc nArgs : Nat} (abi : AbiSpec) (xs : List (BitVec 64))
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    (hNone : sendKeyProg.fns sym = none) (hcall : (sendKeyExt E.F E.m E.cs E.hs E.as_ E.fs).calls sym cc (ofAbiGpr cc nArgs 1 abi))
    (hargs : envGetList env argVars = xs.map (.int .w64)) (hlen : xs.length = nArgs)
    (hPre : Pre ⊢ (abi.pre (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).argLocs (xs.map (.int .w64))) ∗ Frame))
    (hCont : ∀ r : BitVec 64, (abi.post (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).argLocs (xs.map (.int .w64)))
        (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).retLocs ([r].map (.int .w64))) ∗ Frame) ⊢ E.wpOps rest (.int .w64 r :: env) k) :
    Pre ⊢ E.wpOps (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 (sym := sym) (cc := cc) (nArgs := nArgs) (xs := xs) (F := Frame)
    (preFn := fun ys => abi.pre (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).argLocs (ys.map (.int .w64))))
    (postFn := fun ys rs => abi.post (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).argLocs (ys.map (.int .w64)))
      (writeCallConvLocs {} (aapcs64CallConv nArgs 1 0 0 false).retLocs (rs.map (.int .w64))))
    hNone hcall hargs hlen hPre hCont

private theorem dealloc_step_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (ptr : BitVec 64) (cp : Nat)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    (hargs : envGetList env argVars = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cp), .int .w64 1#64]) (hptr : ptr ≠ 0#64)
    (hPre : Pre ⊢ |==> (ptsToUninit ptr cp ∗ E.m.Block ptr cp ∗ E.m.Heap E.pa E.sa ∗ Frame))
    (hCont : (E.m.Heap E.pa E.sa ∗ Frame) ⊢ E.wpOps rest env k) : Pre ⊢ E.wpOps (.call 0 1 argVars :: rest) env k :=
  wpCall0_bupd E (freeBlockNoRefundSpec E.m.Heap E.m.Block ptr cp E.pa E.sa E.fs) [ptr, BitVec.ofNat 64 cp, 1#64]
    rfl (Or.inl ⟨rfl, rfl, ptr, cp, E.pa, E.sa, rfl⟩) hargs rfl
    (by dsimp only [aapcs64CallConv, writeCallConvLocs, freeBlockNoRefundSpec]
        exact Entails.trans hPre (AtomSep.bupd_mono (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hptr⟩ Entails.rfl)))))
    (by dsimp only [aapcs64CallConv, writeCallConvLocs, freeBlockNoRefundSpec]; exact hCont)

private theorem split_sret_err19 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 40) :
    ∃ pad7 pad8 tail8 : List (BitVec 8), pad7.length = 7 ∧ pad8.length = 8 ∧ tail8.length = 8 ∧
      (ptsTo p .full bs ⊢ |==> (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsTo (p + 9#64) .full pad7 ∗
        ptsToUninit (p + 0x10#64) 8 ∗ ptsTo (p + 0x18#64) .full pad8 ∗ ptsTo (p + 0x20#64) .full tail8)) := by
  refine ⟨(bs.drop 9).take 7, (bs.drop 24).take 8, bs.drop 32, by simp [h], by simp [h], by simp [h], ?_⟩
  rw [AtomSep.ptsTo_split_at (bs := bs) (n := 8) (by omega) (by omega),
      AtomSep.ptsTo_split_at (bs := bs.drop 8) (n := 1) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 8 1,
      AtomSep.ptsTo_split_at (bs := bs.drop 9) (n := 7) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 9 7,
      AtomSep.ptsTo_split_at (bs := bs.drop 16) (n := 8) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 16 8,
      AtomSep.ptsTo_split_at (bs := bs.drop 24) (n := 8) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 24 8]
  exact Entails.trans (bupd_pair (uninit_of_ptsTo (n := 8) (by simp [h])) (bupd_pair (uninit_of_ptsTo (n := 1) (by simp [h]))
    (bupd_pair (AtomSep.bupd_intro _) (bupd_pair (uninit_of_ptsTo (n := 8) (by simp [h])) (AtomSep.bupd_intro _))))) (AtomSep.bupd_mono (by sep_perm))

private theorem split_sret_ok (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 40) :
    ∃ pad4 : List (BitVec 8), pad4.length = 4 ∧ (ptsTo p .full bs ⊢ |==> (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 4 ∗
      ptsTo (p + 0x0c#64) .full pad4 ∗ ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 ∗ ptsToUninit (p + 0x20#64) 8)) := by
  refine ⟨(bs.drop 12).take 4, by simp [h], ?_⟩
  rw [AtomSep.ptsTo_split_at (bs := bs) (n := 8) (by omega) (by omega),
      AtomSep.ptsTo_split_at (bs := bs.drop 8) (n := 4) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 8 4,
      AtomSep.ptsTo_split_at (bs := bs.drop 12) (n := 4) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 12 4,
      AtomSep.ptsTo_split_at (bs := bs.drop 16) (n := 8) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 16 8,
      AtomSep.ptsTo_split_at (bs := bs.drop 24) (n := 8) (by simp [h]) (by simp [h]), List.drop_drop, addr_add_nat_add p 24 8]
  exact Entails.trans (bupd_pair (uninit_of_ptsTo (n := 8) (by simp [h])) (bupd_pair (uninit_of_ptsTo (n := 4) (by simp [h]))
    (bupd_pair (AtomSep.bupd_intro _) (bupd_pair (uninit_of_ptsTo (n := 8) (by simp [h]))
      (bupd_pair (uninit_of_ptsTo (n := 8) (by simp [h])) (uninit_of_ptsTo (n := 8) (by simp [h]))))))) (AtomSep.bupd_mono (by sep_perm))

private theorem sendKey_err_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (err : Error) (P : SepProp)
    (hse : E.ch.sendKey (spqrHkdfWith E.F) E.epoch = .error (.err err))
    (hp0 : chainSendKeyPhysCost E.ch E.epoch = 0) (hs0 : chainSendKeySlotsCost E.ch E.epoch = 0)
    (hP : P ⊢ SendKeyResultOwn E.m.Block E.sretPtr .full (.error err)) :
    (VecDequeChainEpochOwn E.m.Block E.selfPtr .full E.ch.links ∗ ChainTailFields E.m.Block E.selfPtr E.ch E.padSelf ∗ P ∗ E.m.Heap E.pa E.sa) ⊢
      sendKeyPost E.F E.m E.selfPtr E.sretPtr E.ch E.epoch E.pa E.sa E.cs E.hs E.as_ E.fs := by
  have hexc : chainSendKeyExcept E.F E.ch E.epoch = .error err := by unfold chainSendKeyExcept; rw [hse]
  dsimp only [sendKeyPost, chainSendKeySpec]; rw [hexc, hp0, hs0, Nat.sub_zero, Nat.sub_zero]; dsimp only
  refine Entails.trans ?_ (pure_sepConj_intro_left hse Entails.rfl)
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pack_chain_own E.m.Block E.selfPtr E.ch E.padSelf E.hself_bnd E.hpadSelf) (AtomSep.sepConj_mono hP Entails.rfl))

private theorem sendKey_blk19_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (E : SendKeyEnv onExit pl)
    (hge_s : ¬ E.epoch < E.ch.sendEpoch) (herr_i : E.ch.epochIdx E.epoch = .error (.epochOutOfRange E.epoch)) :
    (ptsTo E.sretPtr .full E.sretBs ∗ ptsToUninit (E.ab 0) 112 ∗ VecDequeChainEpochOwn E.m.Block E.selfPtr .full E.ch.links ∗
      ChainTailFields E.m.Block E.selfPtr E.ch E.padSelf ∗ E.m.Heap E.pa E.sa) ⊢ E.ctx.wpBlk 19 [.int .w64 E.epoch, .int .w64 E.sretPtr] := by
  have _ := E.hab_bnd
  obtain ⟨pad7, pad8, tail8, hp7, hp8, ht8, hsret⟩ := split_sret_err19 E.sretPtr E.sretBs E.hsretBs
  prog_enter; prog_pure_n 7
  refine wpOps_store_bupd (Entails.trans (AtomSep.sepConj_mono hsret Entails.rfl) (AtomSep.bupd_frame_r _ _)) ?_
  prog_steps; dsimp only [SendKeyEnv.ctx]; prog_reclaim
  exact Entails.trans (by sep_perm) (sendKey_err_post E (.epochOutOfRange E.epoch) _
    (by unfold Chain.sendKey; simp [hge_s, herr_i, ChainResult.ofError, Bind.bind, Except.bind])
    (by simp [chainSendKeyPhysCost, hge_s, herr_i]) (by simp [chainSendKeySlotsCost, hge_s, herr_i])
    (pack_sendKey_err_oor E.m.Block E.sretPtr E.epoch pad7 pad8 tail8 E.hsret_bnd hp7 hp8 ht8))

private theorem sendKey_blk1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (E : SendKeyEnv onExit pl)
    (hlt_send : E.epoch < E.ch.sendEpoch) :
    (ptsTo E.sretPtr .full E.sretBs ∗ ptsToUninit (E.ab 0) 112 ∗ VecDequeChainEpochOwn E.m.Block E.selfPtr .full E.ch.links ∗
      ChainTailFields E.m.Block E.selfPtr E.ch E.padSelf ∗ E.m.Heap E.pa E.sa) ⊢
    E.ctx.wpBlk 1 [.int .w64 E.epoch, .int .w64 E.ch.sendEpoch, .int .w64 E.sretPtr] := by
  have _ := E.hab_bnd
  obtain ⟨pad7, pad8, tail8, hp7, hp8, ht8, hsret0⟩ := split_sret_err19 E.sretPtr E.sretBs E.hsretBs
  have hsret : ptsTo E.sretPtr .full E.sretBs ⊢ |==> (ptsToUninit E.sretPtr 8 ∗ ptsToUninit (E.sretPtr + 8#64) 1 ∗
      ptsTo (E.sretPtr + 9#64) .full pad7 ∗ ptsToUninit (E.sretPtr + 0x10#64) 8 ∗ ptsToUninit (E.sretPtr + 0x18#64) 8 ∗
      ptsTo (E.sretPtr + 0x20#64) .full tail8) :=
    Entails.trans hsret0 (Entails.trans (AtomSep.bupd_mono (Entails.trans (by sep_perm)
      (Entails.trans (bupd_pair (uninit_of_ptsTo (p := E.sretPtr + 0x18#64) hp8) (AtomSep.bupd_intro _)) (AtomSep.bupd_mono (by sep_perm)))))
      (Entails.of_eq (AtomSep.bupd_trans _)))
  prog_enter; prog_pure_n 2
  refine wpOps_store_bupd (Entails.trans (AtomSep.sepConj_mono hsret Entails.rfl) (AtomSep.bupd_frame_r _ _)) ?_
  prog_steps; dsimp only [SendKeyEnv.ctx]; prog_reclaim
  exact Entails.trans (by sep_perm) (sendKey_err_post E (.sendKeyEpochDecreased E.ch.sendEpoch E.epoch) _
    (by unfold Chain.sendKey; simp [hlt_send]) (by simp [chainSendKeyPhysCost, hlt_send]) (by simp [chainSendKeySlotsCost, hlt_send])
    (pack_sendKey_err_decreased E.m.Block E.sretPtr E.ch.sendEpoch E.epoch pad7 tail8 E.hsret_bnd hp7 ht8))

section SendKeyDerive
attribute [local irreducible] spqrHkdfWith

private theorem sendKey_derive_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (bufPtr : BitVec 64) (cap head epochIndex : Nat) (self1 : Chain) (targetLink : ChainEpoch)
    (hlen64 : self1.links.length < 2 ^ 64) (hge_send : ¬ E.epoch < E.ch.sendEpoch) (hidx_ok : ∃ idx0, E.ch.epochIdx E.epoch = .ok idx0)
    (hepochIdx_lt : epochIndex < self1.links.length) (hget_target : self1.links[epochIndex]? = some targetLink)
    (hnext_len : targetLink.send.next.length = 32) (hctr_ne : targetLink.send.ctr ≠ 0xffffffff#32)
    (hsendKey_bridge : ∀ (send' : ChainEpochDirection) (out : BitVec 32 × List (BitVec 8)),
      targetLink.send.nextKey (spqrHkdfWith E.F) = .ok (send', out) →
      E.ch.sendKey (spqrHkdfWith E.F) E.epoch = .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, out))
    (hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ E.pa) (hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ E.sa) :
    (ptsToUninit (E.ab 0) 112 ∗ VecDequeAt E.m.Block E.selfPtr bufPtr cap head self1.links ∗
      ChainTailFields E.m.Block E.selfPtr self1 E.padSelf ∗ ptsTo E.sretPtr .full E.sretBs ∗ E.m.Heap E.pa E.sa) ⊢
    E.ctx.wpBlk 24 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr,
      .int .w64 (BitVec.ofNat 64 self1.links.length), .int .w64 (BitVec.ofNat 64 epochIndex)] := by
  have hab_bnd := E.hab_bnd
  prog_steps_block
  prog_branch_false by rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; simp [BitVec.toNat_ofNat]; omega
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono (vecDequeAt_focus_full E.m.Block E.selfPtr bufPtr cap head epochIndex self1.links hget_target) Entails.rfl) ?_)
  refine sepExists_sepConj_elim_l fun Rfocus => ?_; rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hlen_le, hcap_lt63, hhd_lt, helem_lt, _, _, hbuf_bnd, hrep_focus⟩ => ?_
  let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
  have helem_bnd : elemPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
  rw [AtomSep.sepConj_assoc]
  refine elim_epoch_send_next fun padS capN bufN _ hdirS_bnd hpadS hvecN_bnd hcN_le hcN_lt hbN_ne hbN_bnd => ?_
  rw [show vBufAt E.m.Block capN bufN targetLink.send.next = (ptsTo bufN .full targetLink.send.next ∗ VecTail E.m.Block capN bufN targetLink.send.next.length) by
    dsimp only [vBufAt]; rw [← spqrByteVec_body_eq E.m.Block hcN_le]; simp only [↓reduceIte]]
  dsimp only [VecDequeHdr]; prog_alloca_split (E.ab 0) into [32, 16, 16, 12, 36]; prog_enter; prog_steps_block 7
  have helem_addr : bufPtr + (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex -
      if (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex).ult (BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap) * 112#64 = elemPtr := by
    rw [ring_add_wrap head epochIndex cap (by omega) (by omega), mul112_ofNat]
  rw [helem_addr]; dsimp only [elemPtr, elemIdx]; prog_steps_block
  have hab76_bnd : (E.ab 0 + 76#64).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 76) (n2 := 36) hab_bnd
  have hctr_bnd : (elemPtr + 48#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 48) (n2 := 4) (by omega)
  let R25 := VecDequeHdr E.selfPtr bufPtr cap head self1.links.length ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
    ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 targetLink.send.next.length) ∗ VecTail E.m.Block capN bufN targetLink.send.next.length ∗
    SpqrByteVecOwn E.m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗ ptsTo (elemPtr + 0x34#64) .full padS ∗
    ChainEpochDirOwn E.m.Block (elemPtr + 0x38#64) .full targetLink.recv ∗ Rfocus ∗
    ChainTailFields E.m.Block E.selfPtr self1 E.padSelf ∗ ptsToUninit (E.ab 0) 32 ∗ ptsToUninit (E.ab 0 + 64#64) 12
  obtain ⟨pad4, hp4, hsret⟩ := split_sret_ok E.sretPtr E.sretBs E.hsretBs
  let sretSplit := ptsToUninit E.sretPtr 8 ∗ ptsToUninit (E.sretPtr + 8#64) 4 ∗ ptsTo (E.sretPtr + 0x0c#64) .full pad4 ∗
    ptsToUninit (E.sretPtr + 0x10#64) 8 ∗ ptsToUninit (E.sretPtr + 0x18#64) 8 ∗ ptsToUninit (E.sretPtr + 0x20#64) 8
  refine wpCall0_bupd E (nextKeyInternalSpec E.F E.m.Heap (E.ab 0 + 76#64) bufN (elemPtr + 48#64) targetLink.send.next targetLink.send.ctr E.pa E.sa E.cs E.hs E.fs)
    [E.ab 0 + 76#64, bufN, BitVec.ofNat 64 targetLink.send.next.length, elemPtr + 48#64]
    (Frame := ptsToUninit (E.ab 0 + 32#64) 16 ∗ ptsToUninit (E.ab 0 + 48#64) 16 ∗ sretSplit ∗ R25)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, E.ab 0 + 76#64, bufN, elemPtr + 48#64, targetLink.send.next, targetLink.send.ctr, E.pa, E.sa, rfl⟩)) rfl rfl ?_ ?_
  · rw [writeCallConv_4_0]; dsimp only [nextKeyInternalSpec, R25, VecDequeHdr, sretSplit]
    refine Entails.trans (by sep_perm) (Entails.trans (bupd_pair hsret (AtomSep.bupd_intro _)) (AtomSep.bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, by rw [hnext_len], rfl, hnext_len, hctr_ne, hab76_bnd, by omega, hctr_bnd, by omega, by omega⟩ Entails.rfl))
  rw [writeCallConv_4_0]; dsimp only [nextKeyInternalSpec, SendKeyEnv.wpOps]; rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hnki_eq, hnext'_len, houtKey_len⟩ => ?_
  generalize (spqrHkdfWith E.F (List.replicate 32 0#8) targetLink.send.next
    (CryptoGames.HMAC.toBEBytes 4 (targetLink.send.ctr + 1#32) ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64) = genr8r at hnki_eq hnext'_len houtKey_len ⊢
  let ctr' := targetLink.send.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
  let send' : ChainEpochDirection := { targetLink.send with next := next', ctr := ctr' }
  have houtKey_split := split_bytes32_as_u128x2 houtKey_len
  rw [show E.ab 0 + 76#64 + 4#64 = E.ab 0 + 80#64 from addr_add_nat_add (E.ab 0) 76 4,
      show ptsTo (E.ab 0 + 80#64) .full outKey = (ptsTo (E.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE outKey 0)) ∗
        ptsTo (E.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE outKey 16))) by
        conv => lhs; dsimp only [outKey]; rw [houtKey_split]
        rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes128 _).length = 16#64 from rfl, addr_add_nat_add (E.ab 0) 80 16]]
  prog_steps_block
  refine wpCall0_bupd E rustNoAllocShimSpec [] rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl
    (by dsimp only [aapcs64CallConv, writeCallConvLocs, rustNoAllocShimSpec]; exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (AtomSep.bupd_intro _)) ?_
  dsimp only [aapcs64CallConv, writeCallConvLocs, rustNoAllocShimSpec, SendKeyEnv.wpOps]; rw [AtomSep.emp_sepConj]; prog_steps_block
  let Ralloc := ptsTo (E.ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE outKey 0)) ∗ ptsTo (E.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE outKey 16)) ∗
    ptsToU32 (E.ab 0 + 76#64) .full ctr' ∗ ptsTo (E.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE outKey 0)) ∗
    ptsTo (E.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE outKey 16)) ∗ ptsTo bufN .full next' ∗ ptsToU32 (elemPtr + 48#64) .full ctr' ∗ sretSplit ∗ R25
  refine wpCall1 E (rdlAllocSpec E.m.Heap E.m.Block (E.pa - mallocPhysCost 35) (E.sa - mallocSlotsCost 35) E.as_) [32#64, 1#64] (Frame := Ralloc)
    rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, E.pa - mallocPhysCost 35, E.sa - mallocSlotsCost 35, rfl⟩))) rfl rfl ?_ ?_
  · rw [writeCallConv_2_1_arg]; dsimp only [rdlAllocSpec]
    exact Entails.trans (by dsimp only [Ralloc]; sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 32 ≤ _; omega, by change mallocSlotsCost 32 ≤ _; omega⟩ Entails.rfl))
  intro outBufPtr; rw [writeCallConv_2_1_arg, writeCallConv_2_1_ret]; dsimp only [rdlAllocSpec, SendKeyEnv.wpOps]; rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨houtBuf_ne, _, _, houtBuf_bnd⟩ => ?_
  prog_steps_block; prog_branch_false by simp [houtBuf_ne]
  rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; dsimp only [Ralloc, sretSplit, R25]
  prog_alloca_split outBufPtr into [16, 16]; prog_steps; prog_reclaim
  have hout_eq : (ptsTo outBufPtr .full (leBytes128 (word128OfBytesLE outKey 0)) ∗ ptsTo (outBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE outKey 16))) ⊢ ptsTo outBufPtr .full outKey := by
    have happ := ptsTo_append (addr := outBufPtr) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE outKey 0)) (bs2 := leBytes128 (word128OfBytesLE outKey 16)) (by simp)
    rw [← houtKey_split, show BitVec.ofNat 64 (leBytes128 _).length = 16#64 from rfl] at happ; exact Entails.of_eq happ.symm
  have hpack_ce : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
      ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 targetLink.send.next.length) ∗ ptsTo bufN .full next' ∗ VecTail E.m.Block capN bufN targetLink.send.next.length ∗
      SpqrByteVecOwn E.m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗ ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗
      ptsTo (elemPtr + 0x34#64) .full padS ∗ ChainEpochDirOwn E.m.Block (elemPtr + 0x38#64) .full targetLink.recv) ⊢
      ChainEpochOwn E.m.Block elemPtr .full { targetLink with send := send' } := by
    have hnext'_le : next'.length ≤ capN := by rw [hnext'_len]; omega
    rw [hnext_len]; unfold ChainEpochOwn; dsimp only; refine pure_sepConj_intro_left helem_bnd ?_
    have hv : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 32) ∗ ptsTo bufN .full next' ∗ VecTail E.m.Block capN bufN 32) ⊢ SpqrByteVecOwn E.m.Block elemPtr .full next' := by
      unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ capN); apply Entails.trans _ (sepExists_intro _ bufN)
      refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hvecN_bnd, hnext'_le, hcN_lt, hbN_ne, hbN_bnd⟩ Entails.rfl)
      rw [spqrByteVec_body_eq E.m.Block hnext'_le, hnext'_len]; sep_perm
    have hd : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 32) ∗ ptsTo bufN .full next' ∗ VecTail E.m.Block capN bufN 32 ∗
        SpqrByteVecOwn E.m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗ ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗
        ptsTo (elemPtr + 0x34#64) .full padS) ⊢ ChainEpochDirOwn E.m.Block elemPtr .full send' := by
      unfold ChainEpochDirOwn; dsimp only [send']; apply Entails.trans _ (sepExists_intro _ padS)
      exact pure_sepConj_intro_left ⟨hdirS_bnd, hpadS⟩ (Entails.trans (by sep_perm) (sepConj_mono_left _ hv))
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hd)
  have hsend_ok := hsendKey_bridge send' (ctr', outKey) (by unfold ChainEpochDirection.nextKey; rw [hnki_eq]; rfl)
  have hexc_ok : chainSendKeyExcept E.F E.ch E.epoch = .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, (ctr', outKey)) := by
    unfold chainSendKeyExcept; rw [hsend_ok]
  obtain ⟨idx0, hidx0⟩ := hidx_ok
  have hsret10 : (ptsToU64 (E.sretPtr + 0x10#64) .full 32#64 ∗ ptsToU64 (E.sretPtr + 0x18#64) .full outBufPtr) =
      ptsTo (E.sretPtr + 0x10#64) .full (leBytes64 32#64 ++ leBytes64 outBufPtr) := by
    rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 32#64).length = 8#64 from rfl, addr_add_nat_add E.sretPtr 16 8]; rfl
  dsimp only [sendKeyPost, chainSendKeySpec]
  rw [hexc_ok, show chainSendKeyPhysCost E.ch E.epoch = mallocPhysCost 35 + mallocPhysCost 32 by simp [chainSendKeyPhysCost, hge_send, hidx0],
    show chainSendKeySlotsCost E.ch E.epoch = mallocSlotsCost 35 + mallocSlotsCost 32 by simp [chainSendKeySlotsCost, hge_send, hidx0], Nat.sub_sub, Nat.sub_sub]; dsimp only
  refine Entails.trans ?_ (pure_sepConj_intro_left hsend_ok Entails.rfl)
  have hsr := pack_sendKey_ok E.m.Block E.sretPtr outBufPtr ctr' outKey pad4 E.hsret_bnd hp4 houtKey_len houtBuf_ne houtBuf_bnd
  have hvd := Entails.trans (hrep_focus { targetLink with send := send' }) (pack_vecDequeOwn_of_at E.m.Block E.selfPtr bufPtr cap head _)
  have hch := pack_chain_own E.m.Block E.selfPtr { self1 with links := self1.links.set epochIndex { targetLink with send := send' } } E.padSelf E.hself_bnd E.hpadSelf
  refine Entails.trans ?_ (AtomSep.sepConj_mono hch (AtomSep.sepConj_mono hsr Entails.rfl))
  refine Entails.trans ?_ (AtomSep.sepConj_mono (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpack_ce)) hvd))
    (AtomSep.sepConj_mono (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hout_eq)))))) Entails.rfl))
  rw [← hsret10]; dsimp only [Val.encodeLE, ctr']
  change (ptsToU64 E.sretPtr .full 0#64 ∗ ptsToU64 (E.sretPtr + 0x20#64) .full 32#64 ∗ ptsTo (outBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE outKey 16)) ∗
    ptsTo outBufPtr .full (leBytes128 (word128OfBytesLE outKey 0)) ∗ ptsToU64 (E.sretPtr + 0x18#64) .full outBufPtr ∗
    ptsToU64 (E.sretPtr + 0x10#64) .full 32#64 ∗ ptsToU32 (E.sretPtr + 8#64) .full (targetLink.send.ctr + 1#32) ∗ _) ⊢ _
  sep_perm

private theorem sendKey_blk23_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (bufPtr : BitVec 64) (cap head1 idx0 rem : Nat) (targetLink : ChainEpoch)
    (abSlot : SepProp) (habSlot : abSlot ⊢ |==> ptsToUninit (E.ab 0) 112)
    (hge_send : ¬ E.epoch < E.ch.sendEpoch) (hne_send : (E.ch.sendEpoch != E.epoch) = true)
    (hidx0_ok : E.ch.epochIdx E.epoch = .ok idx0) (hidx0_lt : idx0 < E.ch.links.length) (hget0 : E.ch.links[idx0]? = some targetLink)
    (hnext_len : targetLink.send.next.length = 32) (hctr_ne : targetLink.send.ctr ≠ 0xffffffff#32)
    (hidx_ge1 : 1 ≤ idx0) (hrem_eq : rem = idx0 - 1)
    (hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ E.pa) (hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ E.sa) :
    (abSlot ∗ VecDequeAt E.m.Block E.selfPtr bufPtr cap head1 (E.ch.links.drop rem) ∗
      ChainTailFields E.m.Block E.selfPtr { E.ch with sendEpoch := E.epoch } E.padSelf ∗ ptsTo E.sretPtr .full E.sretBs ∗ E.m.Heap E.pa E.sa) ⊢
    E.ctx.wpBlk 23 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 (E.ch.links.drop rem).length)] := by
  let links1 := E.ch.links.drop rem
  have hlinks1_gt1 : 1 < links1.length := by dsimp only [links1]; rw [List.length_drop]; omega
  rcases hl1 : links1 with _ | ⟨x0, xs1⟩; · exfalso; rw [hl1] at hlinks1_gt1; simp at hlinks1_gt1
  rw [show E.ch.links.drop rem = x0 :: xs1 from hl1]
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono (vecDequeAt_focus_full E.m.Block E.selfPtr bufPtr cap head1 0 (x0 :: xs1) rfl) Entails.rfl) ?_)
  refine sepExists_sepConj_elim_l fun Rf0 => ?_; rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hc1_lt63, hhd1_lt, _, _, _, hb1_bnd, hrep0⟩ => ?_
  have hslot0 : (if head1 + 0 < cap then head1 + 0 else head1 + 0 - cap) = head1 := by simp [hhd1_lt]
  let p0 := bufPtr + BitVec.ofNat 64 (head1 * 112)
  have hp0_bnd : p0.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := head1 * 112) (n2 := 112) (by omega)
  simp only [hslot0]; rw [AtomSep.sepConj_assoc]
  refine elim_epoch_send_next fun padS0 capN0 bufN0 _ hdS0_bnd hpadS0 hvN0_bnd hcN0_le hcN0_lt hbN0_ne hbN0_bnd => ?_
  dsimp only [VecDequeHdr]; prog_enter; prog_steps_block 7
  have hp0_addr : bufPtr + (BitVec.ofNat 64 head1 - if (BitVec.ofNat 64 head1).ult (BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap) * 112#64 = p0 := by
    rw [show (BitVec.ofNat 64 head1).ult (BitVec.ofNat 64 cap) = true by rw [BitVec.ult_eq_decide, decide_eq_true_eq]; simp [BitVec.toNat_ofNat]; omega]
    simp only [↓reduceIte, BitVec.sub_zero, mul112_ofNat, p0]
  rw [hp0_addr]; dsimp only [p0]
  refine wpOps_store_bupd (Q := ptsToUninit (E.ab 0) 112 ∗ (if capN0 = 0 then emp else ptsToUninit bufN0 capN0 ∗ E.m.Block bufN0 capN0) ∗
      VecDequeHdr E.selfPtr bufPtr cap head1 (x0 :: xs1).length ∗ ptsToU64 p0 .full (BitVec.ofNat 64 capN0) ∗ ptsToU64 (p0 + 8#64) .full bufN0 ∗
      ptsToU64 (p0 + 0x10#64) .full (BitVec.ofNat 64 x0.send.next.length) ∗ SpqrByteVecOwn E.m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
      ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0 ∗ ChainEpochDirOwn E.m.Block (p0 + 0x38#64) .full x0.recv ∗ Rf0 ∗
      ChainTailFields E.m.Block E.selfPtr { E.ch with sendEpoch := E.epoch } E.padSelf ∗ ptsTo E.sretPtr .full E.sretBs ∗ E.m.Heap E.pa E.sa) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair habSlot (bupd_pair (clear_vec_buf E.m.Block capN0 bufN0 x0.send.next hcN0_le hcN0_lt) (AtomSep.bupd_intro _)))
      (AtomSep.bupd_mono (by dsimp only [VecDequeHdr]; sep_perm)))
  prog_steps_block 1; prog_term
  have hclr_ep : (ptsToU64 p0 .full (BitVec.ofNat 64 capN0) ∗ ptsToU64 (p0 + 8#64) .full bufN0 ∗ ptsToU64 (p0 + 0x10#64) .full 0#64 ∗
      (if capN0 = 0 then emp else ptsToUninit bufN0 capN0 ∗ E.m.Block bufN0 capN0) ∗ SpqrByteVecOwn E.m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
      ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0 ∗ ChainEpochDirOwn E.m.Block (p0 + 0x38#64) .full x0.recv) ⊢
      ChainEpochOwn E.m.Block p0 .full { x0 with send := x0.send.clearNext } := by
    have hv := pack_empty_vec_own E.m.Block p0 bufN0 capN0 hvN0_bnd hcN0_lt hbN0_ne hbN0_bnd
    have hd : (SpqrByteVecOwn E.m.Block p0 .full [] ∗ SpqrByteVecOwn E.m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
        ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0) ⊢ ChainEpochDirOwn E.m.Block p0 .full x0.send.clearNext := by
      unfold ChainEpochDirOwn ChainEpochDirection.clearNext; dsimp only; apply Entails.trans _ (sepExists_intro _ padS0)
      exact pure_sepConj_intro_left ⟨hdS0_bnd, hpadS0⟩ (by sep_perm)
    unfold ChainEpochOwn; dsimp only
    exact pure_sepConj_intro_left hp0_bnd (Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hv)) (Entails.trans (by sep_perm) (sepConj_mono_left _ hd)))
  simp only [hslot0] at hrep0
  have hclr_eq : (x0 :: xs1).set 0 { x0 with send := x0.send.clearNext } = Chain.clearSendNextPrefix 1 links1 := by rw [hl1]; rfl
  let self1 : Chain := { E.ch with sendEpoch := E.epoch, links := Chain.clearSendNextPrefix 1 links1 }
  have hidx_sub : idx0 - rem = 1 := by omega
  have hget1 : self1.links[1]? = some targetLink := by
    have htgt := sendKey_target_link_eq (ch := E.ch) (epoch := E.epoch) hidx0_lt
    simp only [hne_send, ↓reduceIte, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH] at htgt
    have hself1_get : (Chain.clearSendNextPrefix (idx0 - rem) links1)[idx0 - rem]? = E.ch.links[idx0]? := by simpa [hrem_eq, links1] using htgt.2
    rw [hidx_sub] at hself1_get; exact hself1_get.trans hget0
  have hlen1 : (x0 :: xs1).length = self1.links.length := by dsimp only [self1]; rw [length_clearSendNextPrefix, hl1]
  rw [hlen1, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  refine Entails.trans ?_ (sendKey_derive_ok E bufPtr cap head1 1 self1 targetLink
    (by dsimp only [self1]; rw [length_clearSendNextPrefix, hl1]; omega) hge_send ⟨idx0, hidx0_ok⟩
    (by dsimp only [self1]; rw [length_clearSendNextPrefix]; omega) hget1 hnext_len hctr_ne ?_ hphys hslots)
  · rw [← hlen1]; change (ptsToU64 (p0 + 16#64) .full 0#64 ∗ _) ⊢ _
    let F23 := ptsToUninit (E.ab 0) 112 ∗ ChainTailFields E.m.Block E.selfPtr self1 E.padSelf ∗ ptsTo E.sretPtr .full E.sretBs ∗ E.m.Heap E.pa E.sa
    let H23 := VecDequeHdr E.selfPtr bufPtr cap head1 (x0 :: xs1).length ∗ Rf0
    have hvd : (ptsToU64 p0 .full (BitVec.ofNat 64 capN0) ∗ ptsToU64 (p0 + 8#64) .full bufN0 ∗ ptsToU64 (p0 + 0x10#64) .full 0#64 ∗
        (if capN0 = 0 then emp else ptsToUninit bufN0 capN0 ∗ E.m.Block bufN0 capN0) ∗ SpqrByteVecOwn E.m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
        ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0 ∗ ChainEpochDirOwn E.m.Block (p0 + 0x38#64) .full x0.recv ∗ H23) ⊢
        VecDequeAt E.m.Block E.selfPtr bufPtr cap head1 self1.links := by
      refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hclr_ep (Entails.rfl (P := H23)))) ?_
      rw [show self1.links = (x0 :: xs1).set 0 { x0 with send := x0.send.clearNext } from hclr_eq.symm]
      exact Entails.trans (by dsimp only [H23]; sep_perm) (hrep0 { x0 with send := x0.send.clearNext })
    exact Entails.trans (by dsimp only [F23, H23, self1, ChainTailFields]; sep_perm) (Entails.trans (AtomSep.sepConj_mono hvd (Entails.rfl (P := F23))) (by dsimp only [F23]; sep_perm))
  · intro send' out hnk; unfold Chain.sendKey
    simp only [hge_send, ↓reduceIte, hidx0_ok, hne_send, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
    dsimp only [self1, links1] at hidx_sub hget1 ⊢; rw [← hrem_eq, hidx_sub, hget1]; dsimp only; rw [hnk]

private theorem sendKey_drop_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (frontPtr : BitVec 64) (e : ChainEpoch) (restLen remPlus1 head' : Nat)
    (P24 R11 : SepProp) (padS padR : List (BitVec 8)) (c0 c1 c2 c3 : Nat) (p0 p1 p2 p3 : BitVec 64)
    (hpS : padS.length = 4) (hpR : padR.length = 4)
    (hl0 : e.send.next.length ≤ c0) (hc0_lt : c0 < 2 ^ 63) (hp0_ne : p0 ≠ 0#64)
    (hl1 : e.send.prev.data.length ≤ c1) (hc1_lt : c1 < 2 ^ 63) (hp1_ne : p1 ≠ 0#64)
    (hl2 : e.recv.next.length ≤ c2) (hc2_lt : c2 < 2 ^ 63) (hp2_ne : p2 ≠ 0#64)
    (hl3 : e.recv.prev.data.length ≤ c3) (hc3_lt : c3 < 2 ^ 63) (hp3_ne : p3 ≠ 0#64)
    (hP24 : P24 ⊢ |==> ptsToUninit (E.ab 0 + 24#64) 8)
    (hB7 : (ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ ptsToUninit frontPtr 112 ∗ R11 ∗ E.m.Heap E.pa E.sa) ⊢
      E.ctx.wpBlk 7 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr,
        .int .w64 (BitVec.ofNat 64 restLen), .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head')]) :
    (EpochFields frontPtr e padS padR c0 c1 c2 c3 p0 p1 p2 p3 ∗ vBufAt E.m.Block c0 p0 e.send.next ∗ vBufAt E.m.Block c1 p1 e.send.prev.data ∗
      vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data ∗ P24 ∗ R11 ∗ E.m.Heap E.pa E.sa) ⊢
    E.ctx.wpBlk 11 [.int .w64 (BitVec.ofNat 64 c0), .int .w64 frontPtr, .int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64),
      .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 restLen), .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head')] := by
  let baseLoop := ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ ptsToUninit frontPtr 112 ∗ R11
  have hB17 : (baseLoop ∗ E.m.Heap E.pa E.sa ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) ⊢
      E.ctx.wpBlk 17 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 restLen),
        .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head'), .int .w64 (BitVec.ofNat 64 c3)] := by
    prog_steps_block; prog_branch
    · rename_i h; simp only [vBufAt, (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp h), ite_true]; exact Entails.trans (by dsimp only [baseLoop]; sep_perm) hB7
    · rename_i h; dsimp only [baseLoop]; prog_steps_block
      refine dealloc_step_bupd E p3 c3 (Frame := baseLoop) rfl hp3_ne
        (Entails.trans (by sep_perm) (Entails.trans (bupd_pair (drop_vec_buf E.m.Block c3 p3 _ (fun h0 => by simp [h0] at h) hl3 hc3_lt) (AtomSep.bupd_intro _)) (AtomSep.bupd_mono (by dsimp only [baseLoop]; sep_perm)))) ?_
      prog_steps_block 1; prog_term; exact Entails.trans (by dsimp only [baseLoop]; sep_perm) hB7
  have hB15 : (baseLoop ∗ E.m.Heap E.pa E.sa ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) ⊢
      E.ctx.wpBlk 15 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 restLen),
        .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head'), .int .w64 (BitVec.ofNat 64 c3), .int .w64 (BitVec.ofNat 64 c2), .int .w64 p2] := by
    prog_steps_block; prog_branch
    · rename_i h; simp only [vBufAt, (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp h), ite_true]; exact Entails.trans (by sep_perm) hB17
    · rename_i h; prog_steps_block
      refine dealloc_step_bupd E p2 c2 (Frame := baseLoop ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) rfl hp2_ne
        (Entails.trans (by sep_perm) (Entails.trans (bupd_pair (drop_vec_buf E.m.Block c2 p2 _ (fun h0 => by simp [h0] at h) hl2 hc2_lt) (AtomSep.bupd_intro _)) (AtomSep.bupd_mono (by sep_perm)))) ?_
      prog_steps_block 1; prog_term; exact Entails.trans (by sep_perm) hB17
  have hB13 : (baseLoop ∗ E.m.Heap E.pa E.sa ∗ vBufAt E.m.Block c1 p1 e.send.prev.data ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) ⊢
      E.ctx.wpBlk 13 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 restLen),
        .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head'), .int .w64 (BitVec.ofNat 64 c3),
        .int .w64 (BitVec.ofNat 64 c2), .int .w64 p2, .int .w64 (BitVec.ofNat 64 c1), .int .w64 p1] := by
    prog_steps_block; prog_branch
    · rename_i h; simp only [vBufAt, (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp h), ite_true]; exact Entails.trans (by sep_perm) hB15
    · rename_i h; prog_steps_block
      refine dealloc_step_bupd E p1 c1 (Frame := baseLoop ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) rfl hp1_ne
        (Entails.trans (by sep_perm) (Entails.trans (bupd_pair (drop_vec_buf E.m.Block c1 p1 _ (fun h0 => by simp [h0] at h) hl1 hc1_lt) (AtomSep.bupd_intro _)) (AtomSep.bupd_mono (by sep_perm)))) ?_
      prog_steps_block 1; prog_term; exact Entails.trans (by sep_perm) hB15
  have hpack_front := pack_epoch_uninit frontPtr e padS padR c0 c1 c2 c3 p0 p1 p2 p3 hpS hpR
  have hloads : ∀ (F11 : SepProp),
      ((ptsToU64 (frontPtr + 0x18#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (frontPtr + 0x20#64) .full p1 ∗
        ptsToU64 (frontPtr + 0x38#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (frontPtr + 0x40#64) .full p2 ∗
        ptsToU64 (frontPtr + 0x50#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (frontPtr + 0x58#64) .full p3 ∗ F11) ⊢
        E.wpOps [.store .w64 0 1, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [27, 0]]
          [.int .w64 (E.ab 0 + 24#64), .int .w64 p3, .int .w64 (frontPtr + 88#64), .int .w64 8#64, .int .w64 (BitVec.ofNat 64 c3),
           .int .w64 (frontPtr + 80#64), .int .w64 80#64, .int .w64 p2, .int .w64 (frontPtr + 64#64), .int .w64 8#64,
           .int .w64 (BitVec.ofNat 64 c2), .int .w64 (frontPtr + 56#64), .int .w64 56#64, .int .w64 p1, .int .w64 (frontPtr + 32#64),
           .int .w64 8#64, .int .w64 (BitVec.ofNat 64 c1), .int .w64 (frontPtr + 24#64), .int .w64 24#64,
           .int .w64 (BitVec.ofNat 64 head'), .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 restLen),
           .int .w64 E.selfPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.sretPtr, .int .w64 frontPtr, .int .w64 (BitVec.ofNat 64 c0)]
          (fun env' => wpTerm (progArch arm64V4Arch .erased sendKeyProg E.ctx.ext {} fun o _ => onExit o) .erased E.ctx.ext 11
            (wpBlockTerm (progArch arm64V4Arch .erased sendKeyProg E.ctx.ext {} fun o _ => onExit o) .erased E.ctx.ext {} sendKeyL2 E.ab E.ctx.post E.ctx.post fun o _ => onExit o)
            E.ctx.post E.ctx.post (.condBr 0 13 [26, 25, 24, 23, 22, 21, 6, 12, 9, 18, 15] 12 [28, 27, 26, 25, 24, 23, 22, 21, 6, 12, 9, 18, 15]) env')) →
      (ptsToU64 (frontPtr + 0x18#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (frontPtr + 0x20#64) .full p1 ∗
        ptsToU64 (frontPtr + 0x38#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (frontPtr + 0x40#64) .full p2 ∗
        ptsToU64 (frontPtr + 0x50#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (frontPtr + 0x58#64) .full p3 ∗ F11) ⊢
      E.ctx.wpBlk 11 [.int .w64 (BitVec.ofNat 64 c0), .int .w64 frontPtr, .int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64),
        .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 restLen), .int .w64 (BitVec.ofNat 64 remPlus1), .int .w64 (BitVec.ofNat 64 head')] := by
    intro F11 hnext; prog_enter; prog_steps_block 6; prog_pure_n 2; prog_load; prog_pure_n 2; prog_load; prog_pure_n 2; prog_load; prog_pure_n 1; exact hnext
  refine Entails.trans (by dsimp only [EpochFields]; sep_perm) (hloads _ ?_)
  by_cases hc0 : c0 = 0
  · subst hc0; simp only [vBufAt, ite_true]
    refine wpOps_store_bupd (Q := ptsToUninit (E.ab 0 + 24#64) 8 ∗ ptsToUninit frontPtr 112 ∗ R11 ∗ E.m.Heap E.pa E.sa ∗
        vBufAt E.m.Block c1 p1 e.send.prev.data ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) ?_ ?_
    · exact Entails.trans (by dsimp only [EpochFields]; sep_perm) (Entails.trans (bupd_pair hP24 (bupd_pair hpack_front (AtomSep.bupd_intro _)))
        (AtomSep.bupd_mono (by dsimp only [vBufAt]; sep_perm)))
    prog_steps_block 2; prog_term; dsimp only [Val.encodeLE]
    change (ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ _) ⊢ _; exact Entails.trans (by dsimp only [baseLoop]; sep_perm) hB13
  · let ERest := EpochFields frontPtr e padS padR c0 c1 c2 c3 p0 p1 p2 p3 ∗ R11 ∗ E.m.Heap E.pa E.sa ∗
      vBufAt E.m.Block c0 p0 e.send.next ∗ vBufAt E.m.Block c1 p1 e.send.prev.data ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data
    refine wpOps_store_bupd (Q := ptsToUninit (E.ab 0 + 24#64) 8 ∗ ERest)
      (Entails.trans (by dsimp only [ERest, EpochFields]; sep_perm) (bupd_pair hP24 (AtomSep.bupd_intro ERest))) ?_
    prog_steps_block 2; prog_term
    prog_branch_false by rw [beq_eq_false_iff_ne]; intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [Val.encodeLE, ERest, EpochFields]; change (ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ _) ⊢ _; prog_steps_block
    refine dealloc_step_bupd E p0 c0 (Frame := baseLoop ∗ vBufAt E.m.Block c1 p1 e.send.prev.data ∗ vBufAt E.m.Block c2 p2 e.recv.next ∗ vBufAt E.m.Block c3 p3 e.recv.prev.data) rfl hp0_ne
      (Entails.trans (by dsimp only [EpochFields]; sep_perm) (Entails.trans (bupd_pair (drop_vec_buf E.m.Block c0 p0 _ hc0 hl0 hc0_lt)
        (bupd_pair hpack_front (AtomSep.bupd_intro _))) (AtomSep.bupd_mono (by dsimp only [baseLoop]; sep_perm)))) ?_
    prog_steps_block 1; prog_term; exact Entails.trans (by sep_perm) hB13

private theorem sendKey_pop_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (E : SendKeyEnv onExit pl) (bufPtr : BitVec 64) (cap : Nat) (R : SepProp)
    (hhdr_bnd : E.selfPtr.toNat + 0x20 ≤ 2 ^ 64) (hcap_lt63 : cap * 112 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64) :
    ∀ (rem : Nat) (curLinks : List ChainEpoch) (curHead : Nat) (P24 : SepProp),
      1 ≤ rem → rem < curLinks.length → curLinks.length ≤ cap → curHead < cap → (P24 ⊢ |==> ptsToUninit (E.ab 0 + 24#64) 8) →
      (∀ (head1 : Nat) (P24' : SepProp), head1 < cap → (P24' ⊢ |==> ptsToUninit (E.ab 0 + 24#64) 8) →
        (ptsToU64 (E.ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (E.ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          P24' ∗ VecDequeAt E.m.Block E.selfPtr bufPtr cap head1 (curLinks.drop rem) ∗ E.m.Heap E.pa E.sa ∗ R) ⊢
        E.ctx.wpBlk 22 [.int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64), .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 (curLinks.drop rem).length)]) →
      (ptsToU64 (E.ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (E.ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
        P24 ∗ VecDequeAt E.m.Block E.selfPtr bufPtr cap curHead curLinks ∗ E.m.Heap E.pa E.sa ∗ R) ⊢
      E.ctx.wpBlk 9 [.int .w64 (BitVec.ofNat 64 curLinks.length), .int .w64 E.sretPtr, .int .w64 (E.ab 0 + 112#64),
        .int .w64 E.selfPtr, .int .w64 (BitVec.ofNat 64 curLinks.length), .int .w64 (BitVec.ofNat 64 (rem + 1)), .int .w64 (BitVec.ofNat 64 curHead)] := by
  intro rem; induction rem with
  | zero => intro _ _ _ h1; omega
  | succ k ih =>
    intro curLinks curHead P24 _ hk_lt hcl_le hch_lt hP24 hk_cont
    rcases curLinks with _ | ⟨e, rest⟩; · simp at hk_lt
    prog_steps_block
    prog_branch_false by rw [beq_eq_false_iff_ne]; intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; simp only [List.length_cons] at hcl_le; have := hcap_lt63; omega
    obtain ⟨hhd'_lt, Rpop, hex_pop, hrep_pop⟩ := vecDeque_pop_front E.m.Block E.selfPtr bufPtr cap curHead e rest hhdr_bnd hcl_le hcap_lt63 hch_lt hbuf_ne hbuf_al hbuf_bnd
    have hex_pop' : VecDequeAt E.m.Block E.selfPtr bufPtr cap curHead (e :: rest) ⊢
        ChainEpochOwn E.m.Block (bufPtr + BitVec.ofNat 64 (curHead * 112)) .full e ∗ VecDequeHdr E.selfPtr bufPtr cap curHead (e :: rest).length ∗ Rpop := by
      unfold VecDequeAt; exact AtomSep.pure_sepConj_elim_left fun _ =>
        Entails.trans (by dsimp only [VecDequeHdr]; sep_perm)
          (Entails.trans (AtomSep.sepConj_mono hex_pop (Entails.rfl (P := VecDequeHdr E.selfPtr bufPtr cap curHead (e :: rest).length))) (by sep_perm))
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono hex_pop' Entails.rfl) ?_)
    let head' := if curHead + 1 < cap then curHead + 1 else 0
    generalize hfp_def : bufPtr + BitVec.ofNat 64 (curHead * 112) = frontPtr at hrep_pop ⊢
    rw [AtomSep.sepConj_assoc]
    refine elim_epoch_all_vecs fun padS padR c0 c1 c2 c3 p0 p1 p2 p3 hpS hpR hl0 hc0_lt hp0_ne hl1 hc1_lt hp1_ne hl2 hc2_lt hp2_ne hl3 hc3_lt hp3_ne => ?_
    dsimp only [VecDequeHdr, EpochFields]; prog_enter; prog_steps_block 5
    have hhd'_eq : BitVec.ofNat 64 curHead + 1#64 - (if (BitVec.ofNat 64 curHead + 1#64).ult (BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap) = BitVec.ofNat 64 head' := by
      have hw := ring_add_wrap curHead 1 cap (by omega) (by omega)
      have heq : (if curHead + 1 < cap then curHead + 1 else curHead + 1 - cap) = head' := by dsimp only [head']; split <;> omega
      simpa [heq] using hw
    rw [show bufPtr + BitVec.ofNat 64 curHead * 112#64 = frontPtr by rw [← hfp_def, mul112_ofNat], hhd'_eq,
        show BitVec.ofNat 64 (e :: rest).length - 1#64 = BitVec.ofNat 64 rest.length by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    prog_steps_block
    prog_branch_false by rw [beq_eq_false_iff_ne]; intro h0; have h := congrArg BitVec.toNat h0; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; simp at hcl_le; omega
    let R11 := ptsToU64 (E.ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (E.ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗ VecDequeHdr E.selfPtr bufPtr cap head' rest.length ∗ Rpop ∗ R
    refine Entails.trans (by dsimp only [R11, VecDequeHdr, EpochFields]; sep_perm)
      (sendKey_drop_epoch_ok E frontPtr e rest.length (k + 1 + 1) head' P24 R11 padS padR c0 c1 c2 c3 p0 p1 p2 p3
        hpS hpR hl0 hc0_lt hp0_ne hl1 hc1_lt hp1_ne hl2 hc2_lt hp2_ne hl3 hc3_lt hp3_ne hP24 ?_)
    have hrepack : (ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ ptsToUninit frontPtr 112 ∗ R11 ∗ E.m.Heap E.pa E.sa) ⊢
        (ptsToU64 (E.ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (E.ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (E.ab 0 + 24#64) .full p3 ∗ VecDequeAt E.m.Block E.selfPtr bufPtr cap head' rest ∗ E.m.Heap E.pa E.sa ∗ R) := by
      dsimp only [R11, VecDequeHdr]; exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono hrep_pop Entails.rfl) (by sep_perm))
    prog_steps_block; prog_steps_block
    rw [show BitVec.ofNat 64 (k + 1 + 1) - 1#64 = BitVec.ofNat 64 (k + 1) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega]
    have hP24' : ptsToU64 (E.ab 0 + 24#64) .full p3 ⊢ |==> ptsToUninit (E.ab 0 + 24#64) 8 := ptsToU64_uninit (E.ab 0 + 24#64) p3
    by_cases hk0 : k = 0
    · subst hk0; prog_branch_true by decide
      have h22 := hk_cont head' _ hhd'_lt hP24'; simp only [List.drop] at h22; exact Entails.trans hrepack h22
    · prog_branch_false by rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; simp [BitVec.toNat_ofNat]; simp only [List.length_cons] at hk_lt hcl_le; have := hcap_lt63; omega
      exact Entails.trans hrepack (ih rest head' _ (by omega) (by simp at hk_lt; omega) (by simp at hcl_le; omega) hhd'_lt hP24'
        (fun h1 P24'' hh1 h24'' => by simpa [List.drop_succ_cons] using hk_cont h1 P24'' hh1 h24''))

end SendKeyDerive

/-! ## 3. Exported `spqrChainSendKeySym` Contract (`chain_send_key_sym_ok`) -/

public section

/-- Verified `AbiCallOk` contract for `spqrChainSendKeySym` (`Chain::send_key`). -/
theorem chain_send_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
        (bs0 bs1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1
          bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ (pa sa : Nat) (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch
        physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_send_key]
  have hPers : SepPersistent ctx := inferInstance
  have hExt : Arm64ExtSound onExit ctx (sendKeyExt F m concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed)
      (sendKeyStackOf concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed) .sysv := by
    intro s cId c sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ | ⟨rfl, rfl, outPtr, nPtr, cPtr, nxt, ctr, pa, sa, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩
    · have : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hCc.symm.trans rfl); subst this
      have : sig = CallSig.c 3 0 freeStackNeed .sysv := Option.some.inj (hSig.symm.trans rfl); subst this
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp only [freeBlockNoRefundSpec]; omega)
        (fun _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, freeBlockNoRefundSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, freeBlockNoRefundSpec]; exact Entails.rfl)
        (dealloc_no_refund_ok m ptr req pa sa freeStackNeed hdealloc)
    · have : c = aapcs64CallConv 4 0 0 0 false := Option.some.inj (hCc.symm.trans rfl); subst this
      have : sig = CallSig.c 4 0 (176 + concatStackNeed + hkdfStackNeed + freeStackNeed) .sysv := Option.some.inj (hSig.symm.trans rfl); subst this
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp only [nextKeyInternalSpec]; omega)
        (fun _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, nextKeyInternalSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, nextKeyInternalSpec]; exact Entails.rfl)
        (next_key_internal_atom_ok F m outPtr nPtr cPtr nxt ctr pa sa concatStackNeed hkdfStackNeed freeStackNeed hpl hctx hro_cst32 hconcat hhkdf hdealloc)
    · have : c = aapcs64CallConv 0 0 0 0 false := Option.some.inj (hCc.symm.trans rfl); subst this
      have : sig = CallSig.c 0 0 0 .sysv := Option.some.inj (hSig.symm.trans rfl); subst this
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp only [rustNoAllocShimSpec]; omega)
        (fun _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, rustNoAllocShimSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, rustNoAllocShimSpec]; exact Entails.rfl) hshim
    · have : c = aapcs64CallConv 2 1 0 0 false := Option.some.inj (hCc.symm.trans rfl); subst this
      have : sig = CallSig.c 2 1 allocStackNeed .sysv := Option.some.inj (hSig.symm.trans rfl); subst this
      exact fnSpecAt_of_abiCallOk_gpr (by dsimp only [rdlAllocSpec]; omega)
        (fun _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, rdlAllocSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, aapcs64CallConv, writeCallConvLocs, rdlAllocSpec]; exact Entails.rfl) (halloc pa sa)
  have hLinked : Arm64ProgLinked onExit ctx sendKeyProg (sendKeyExt F m concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed)
      (sendKeyStackOf concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx hSymAddr _ _ hEnvCalls
    let mcs := 176 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed
    refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := sendKeyL2) (fnLo := sendKeyL1) (hPers := hPers) rfl (Entails.refl ctx)
      (raiseFn_refines_term arm64V4Arch .erased ctx hPers sendKeyL1 L2Hints.default (rodataCtxOk_nil arm64V4Arch ctx) (rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit chainSendKeyAtom pl ctx spqrChainSendKey_ccTable spqrChainSendKey_cc
        sendKeyHints sendKeyL1 envCtx mcs (fun d => sendKeyStackOf concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed d.sym)
        rfl (fun _ h => h) sendKeyL1_no_tls (Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel))
        (Entails.trans (by sep_cancel) (sendKey_live_veneers hpl)) sendKeyL1_atom_ok ?_ ?_ (hSyms := ?_))
    · intro d hd; simp only [spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [sendKeyStackOf, mcs] <;> omega
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, by simpa [sendKeyExt, sendKeySymAddr, rustDeallocSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
      · refine ⟨rfl, ?_⟩
        rw [← show (sendKeyExt F m concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed).symAddr 1 =
            pl.resolveTarget (.atom LibsignalBinary.Generated.Spqr.rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtomId 0) 0 by
          simp [sendKeyExt, sendKeySymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero]; rfl]
        exact hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall
      · exact ⟨rfl, by simpa [sendKeyExt, sendKeySymAddr, rustNoAllocShimSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hEnvCalls 2 3 calleeCc sig spec hcc hsig hcall⟩
      · exact ⟨rfl, by simpa [sendKeyExt, sendKeySymAddr, rustAllocSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hEnvCalls 3 4 calleeCc sig spec hcc hsig hcall⟩
      · exact ⟨rfl, by simpa [sendKeyExt, sendKeySymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using hEnvCalls 6 5 calleeCc sig spec hcc hsig hcall⟩
    · intro desc hmem; simp only [spqrChainSendKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp [hSymAddr, sendKeyExt, sendKeySymAddr, spqrChainSendKey_hints]
  let v4Spec := sendKeyV4Spec F m selfPtr sretPtr ch epoch physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
  refine AbiCallOk.conseq (by simp only [V4CallSpec.toAbiSpec, chainSendKeySpec, sendKeyStackOf, spqrChainSendKey_hints]; omega)
    (fun rb => by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, sendKeyV4Spec, readCallConvArgs, spqrChainSendKey_cc, chainSendKeySpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, h1, h2, h3, h4⟩ => by subst hx0 hx1 hx8; exact pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4⟩ Entails.rfl)
    (fun _ _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, sendKeyV4Spec, sendKeyPost]; exact Entails.rfl)
    (abiCallOk_of_wpProgCall_noTpidr (tp := 0#64) (sym := 10) (ccId := 0) (spec := v4Spec) hLinked rfl rfl ?_)
  intro args; dsimp only [v4Spec, sendKeyV4Spec]; apply AtomSep.pure_sepConj_elim_left
  rintro ⟨rfl, hsret_bnd, hvalid, hphys_all, hslots_all⟩
  prog_materialize sretPtr; intro sretBs hsretBs
  prog_inline; intro ab _hab
  conv_lhs => rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sendKeyL2.allocas ab =
      midAllocaRes arm64V4Arch.logic [{ size := 112, align := 16 }] ab from rfl, midAllocaRes_arm64_eq, allocaRes_singleton]; dsimp only
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ChainOwn m.Block selfPtr .full ch ∗ (ptsToUninit (ab 0) 112 ∗ ptsTo sretPtr .full sretBs ∗ m.Heap physAvail slotsAvail)) ?_
  unfold ChainOwn; refine sepExists_sepConj_elim_l fun padSelf => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hself_bnd, hpadSelf⟩ => ?_
  let E : SendKeyEnv onExit pl := ⟨F, m, selfPtr, sretPtr, ch, epoch, physAvail, slotsAvail,
    concatStackNeed, hkdfStackNeed, allocStackNeed, freeStackNeed, ab, padSelf, sretBs, hab_bnd, hself_bnd, hsret_bnd, hpadSelf, hsretBs⟩
  change _ ⊢ E.ctx.wpFn [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 epoch]
  prog_steps_block; prog_branch
  · rename_i hge_b
    have hge_send : ¬ epoch < ch.sendEpoch := by rw [BitVec.ule_iff_le] at hge_b; bv_omega
    prog_steps_block; prog_branch
    · rename_i hgt_b
      have herr : ch.epochIdx epoch = .error (.epochOutOfRange epoch) := by
        rw [BitVec.ult_iff_lt] at hgt_b; unfold Chain.epochIdx; simp [show epoch > ch.currentEpoch by bv_omega]
      exact Entails.trans (by dsimp only [ChainTailFields]; sep_perm) (sendKey_blk19_ok E hge_send herr)
    · rename_i hle_b
      have hle_cur : epoch ≤ ch.currentEpoch := by rw [BitVec.ult_iff_lt] at hle_b; bv_omega
      let F3 := ChainTailFields m.Block selfPtr ch padSelf ∗ ptsToUninit (ab 0) 112 ∗ ptsTo sretPtr .full sretBs ∗ m.Heap physAvail slotsAvail
      refine Entails.trans (by dsimp only [F3, ChainTailFields]; sep_perm : _ ⊢ VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗ F3) ?_
      rw [vecDequeChainEpochOwn_eq_exists_cap]; refine sepExists_sepConj_elim_l fun cap => ?_
      rw [vecDequeWithCap_eq_exists_at]; refine sepExists_sepConj_elim_l fun head => sepExists_sepConj_elim_l fun bufPtr => ?_
      refine vecDequeAt_elim fun B0 hhdr_bnd hlen_le hcap_lt63 _ hhd_pos hbuf_ne hbuf_al hbuf_bnd hpack_at0 => ?_
      dsimp only [F3, ChainTailFields, VecDequeHdr]; prog_steps_block; prog_branch
      · rename_i hback_b
        have hback_ge : ch.links.length ≤ (ch.currentEpoch - epoch).toNat := by
          rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hback_b; exact hback_b
        have herr : ch.epochIdx epoch = .error (.epochOutOfRange epoch) := by
          have hgt : ¬ ch.currentEpoch < epoch := by bv_omega
          unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; simp only [hgt, hback_ge, ↓reduceIte]
        refine Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (Entails.trans (AtomSep.sepConj_mono
          (Entails.trans hpack_at0 (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch.links)) Entails.rfl) ?_)
        exact Entails.trans (by dsimp only [ChainTailFields]; sep_perm) (sendKey_blk19_ok E hge_send herr)
      · rename_i hback_f
        have hback_lt : (ch.currentEpoch - epoch).toNat < ch.links.length := by
          rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hback_f; omega
        let idx0 := ch.links.length - 1 - (ch.currentEpoch - epoch).toNat
        have hidx0_lt : idx0 < ch.links.length := by omega
        have hidx0_ok : ch.epochIdx epoch = .ok idx0 := by
          have hgt : ¬ ch.currentEpoch < epoch := by bv_omega
          have hge : ¬ ch.links.length ≤ (ch.currentEpoch - epoch).toNat := by omega
          unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; simp only [hgt, hge, ↓reduceIte]; rfl
        have hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ physAvail := by simpa [chainSendKeyPhysCost, hge_send, hidx0_ok] using hphys_all
        have hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ slotsAvail := by simpa [chainSendKeySlotsCost, hge_send, hidx0_ok] using hslots_all
        let targetLink := ch.links[idx0]'hidx0_lt
        have hget0 : ch.links[idx0]? = some targetLink := List.getElem?_eq_getElem hidx0_lt
        obtain ⟨hnext_len, hctr_ne⟩ := hvalid idx0 targetLink hidx0_ok hget0
        prog_steps_block; rw [mvn_add_epochIdx hle_cur hback_lt (by omega)]; prog_branch
        · rename_i heq_b
          have hne_send : (ch.sendEpoch != epoch) = false := by simp [beq_iff_eq.mp heq_b]
          refine Entails.trans ?_ (sendKey_derive_ok E bufPtr cap head idx0 ch targetLink (by omega) hge_send ⟨idx0, hidx0_ok⟩ hidx0_lt hget0 hnext_len hctr_ne ?_ hphys hslots)
          · exact Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (Entails.trans (AtomSep.sepConj_mono hpack_at0 Entails.rfl) (by dsimp only [ChainTailFields]; sep_perm))
          · intro send' out hnk; dsimp only [E] at hnk ⊢; unfold Chain.sendKey
            simp [hge_send, hidx0_ok, hne_send, hget0, hnk, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · rename_i hne_b
          have hne_send : (ch.sendEpoch != epoch) = true := bne_iff_ne.mpr fun h => hne_b (beq_iff_eq.mpr h)
          prog_steps_block; prog_branch
          · rename_i hlt2_b
            have hidx_lt2 : idx0 < 2 := by rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt2_b; simp only [BitVec.toNat_ofNat] at hlt2_b; omega
            prog_steps_block; prog_branch
            · rename_i hnz_b
              have hidx1 : idx0 = 1 := by
                have : idx0 ≠ 0 := fun h0 => by dsimp only [idx0] at h0; rw [h0] at hnz_b; simp at hnz_b
                omega
              refine Entails.trans ?_ (sendKey_blk23_ok E bufPtr cap head idx0 0 targetLink (ptsToUninit (ab 0) 112) (AtomSep.bupd_intro _)
                hge_send hne_send hidx0_ok hidx0_lt hget0 hnext_len hctr_ne (by omega) (by omega) hphys hslots)
              exact Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (Entails.trans (AtomSep.sepConj_mono hpack_at0 Entails.rfl)
                (by simp only [List.drop_zero]; dsimp only [ChainTailFields]; sep_perm))
            · rename_i hz_b
              have hidx0_z : idx0 = 0 := by
                have := congrArg BitVec.toNat (show BitVec.ofNat 64 idx0 = 0#64 by simpa [idx0] using hz_b); simp [BitVec.toNat_ofNat] at this; omega
              prog_steps_block; let self1 : Chain := { ch with sendEpoch := epoch }
              rw [show BitVec.ofNat 64 idx0 = BitVec.ofNat 64 0 by rw [hidx0_z]]
              refine Entails.trans ?_ (sendKey_derive_ok E bufPtr cap head 0 self1 targetLink (by dsimp only [self1]; omega) hge_send ⟨idx0, hidx0_ok⟩
                (by dsimp only [self1]; omega) (by dsimp only [self1]; simpa [hidx0_z] using hget0) hnext_len hctr_ne ?_ hphys hslots)
              · exact Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (Entails.trans (AtomSep.sepConj_mono hpack_at0 Entails.rfl) (by dsimp only [self1, ChainTailFields]; sep_perm))
              · intro send' out hnk; dsimp only [E] at hnk ⊢
                have hget_z : ch.links[0]? = some targetLink := by simpa [hidx0_z] using hget0
                unfold Chain.sendKey
                simp [hge_send, hidx0_ok, hne_send, hidx0_z, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH, Chain.clearSendNextPrefix, hget_z, hnk, self1, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
          · rename_i hge2_b
            have hidx_ge2 : 2 ≤ idx0 := by rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hge2_b; simp only [BitVec.toNat_ofNat] at hge2_b; omega
            prog_alloca_split (ab 0) into [8, 8, 8, 8, 80]; prog_steps_block
            rw [show BitVec.ofNat 64 idx0 = BitVec.ofNat 64 ((idx0 - 1) + 1) from congrArg (BitVec.ofNat 64) (by omega)]
            let Rloop := ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsTo sretPtr .full sretBs ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 80
            refine Entails.trans ?_ (sendKey_pop_loop_ok E bufPtr cap Rloop hhdr_bnd hcap_lt63 hbuf_ne hbuf_al hbuf_bnd
              (idx0 - 1) ch.links head (ptsToUninit (ab 0 + 24#64) 8) (by omega) (by omega) hlen_le (hhd_pos (by omega)) (AtomSep.bupd_intro _) fun head1 P24' _ hP24' => ?_)
            · exact Entails.trans (by dsimp only [VecDequeHdr]; sep_perm) (Entails.trans (AtomSep.sepConj_mono hpack_at0 Entails.rfl) (by dsimp only [Rloop, ChainTailFields]; sep_perm))
            · prog_steps_block
              prog_branch_false by rw [beq_eq_false_iff_ne]; intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat, List.length_drop] at this; omega
              let abSlot := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full bufPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap) ∗ P24' ∗ ptsToUninit (ab 0 + 32#64) 80
              have hrejoin_ab : abSlot ⊢ |==> ptsToUninit (ab 0) 112 := by
                refine Entails.trans (by dsimp only [abSlot]; sep_perm) (Entails.trans (bupd_pair (ptsToU64_uninit (ab 0 + 8#64) bufPtr)
                  (bupd_pair (ptsToU64_uninit (ab 0 + 16#64) (BitVec.ofNat 64 cap)) (bupd_pair hP24' (AtomSep.bupd_intro _)))) (AtomSep.bupd_mono ?_))
                rw [show ptsToUninit (ab 0) 112 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
                    ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 80) by
                  rw [show (112 : Nat) = 8 + (8 + (8 + (8 + 80))) by decide, AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega),
                    AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega), addr_add_nat_add (ab 0) 8 8, addr_add_nat_add (ab 0) 16 8, addr_add_nat_add (ab 0) 24 8]]
                sep_perm
              exact Entails.trans (by dsimp only [Rloop, abSlot]; sep_perm)
                (sendKey_blk23_ok E bufPtr cap head1 idx0 (idx0 - 1) targetLink abSlot hrejoin_ab hge_send hne_send hidx0_ok hidx0_lt hget0 hnext_len hctr_ne (by omega) rfl hphys hslots)
  · rename_i hlt_b
    exact Entails.trans (by dsimp only [ChainTailFields]; sep_perm) (sendKey_blk1_ok E (by dsimp only [E]; rw [BitVec.ule_iff_le] at hlt_b; bv_omega))

end

end LibsignalBinary.Proofs.Spqr.ChainSend
