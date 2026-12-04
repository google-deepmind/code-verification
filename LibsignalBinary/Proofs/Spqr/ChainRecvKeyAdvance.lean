/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# SPQR v1.6.0 `ChainEpochDirection::keyAdvanceLoop` (`LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance`)

Proves the skipped-key derivation and `KeyHistory::add` reserve loop (`0x198 .. 0x268 -> 0x268`) of
`Chain::recv_key` (`chainRecvKeyAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac SepProp SepPersistent Entails Reaches ReachesAt
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec
  rustAllocSym rdlAllocSpec rustReallocSym rdlReallocGrowSpec rustDeallocSym
)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB KeyHistory ChainEpochDirection chainNextInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom nextKeyInternalAtom sliceConcatAtom hkdfToSliceAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx length_toBEBytes
  hkdfToSliceCallSpec sliceConcat2CallSpec add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reachesAt_done reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (
  add_one_32_beq_zero_false nextKeyInternalUnifiedSpec
  nextKeyInternalUnifiedSpec_frameX16 nextKeyInternalUnifiedSpec_frameX30
  next_key_internal_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (recvStepPhys recvStepSlots)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (
  RecvCsPreserved ctr_ne_max_of_lt
  recv_prev_reserve4 recv_prev_write4_reserve32 recv_prev_write32_gen
)

/-! ## 1. `keyAdvanceLoop` Unfolding Lemmas -/

theorem keyAdvanceLoop_done (hkdf : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Nat →
      List (BitVec 8))
    (self : ChainEpochDirection) (atIdx : BitVec 32) (params : ChainParamsPB)
    (hlt : self.ctr.toNat < atIdx.toNat)
    (hdone : ¬ (self.ctr.toNat + 1 < atIdx.toNat)) :
    ChainEpochDirection.keyAdvanceLoop hkdf self atIdx params = .ok self := by
  have hne : (self.ctr == 0xffffffff#32) = false :=
    beq_false_of_ne (ctr_ne_max_of_lt hlt)
  rw [ChainEpochDirection.keyAdvanceLoop]
  simp [hdone, hne]

theorem keyAdvanceLoop_step (hkdf : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Nat →
      List (BitVec 8))
    (self : ChainEpochDirection) (atIdx : BitVec 32) (params : ChainParamsPB)
    {next' : List (BitVec 8)} {ctr' : BitVec 32} {k : BitVec 32 × List (BitVec 8)}
    (hmore : self.ctr.toNat + 1 < atIdx.toNat)
    (hnk : ChainEpochDirection.nextKeyInternal hkdf self.next self.ctr = .ok (next', ctr', k))
    (hno_ovf : ctr'.toNat + params.maxOooKeysOrDefault.toNat < 2 ^ 32) :
    ChainEpochDirection.keyAdvanceLoop hkdf self atIdx params =
      ChainEpochDirection.keyAdvanceLoop hkdf
        { ctr := ctr'
          next := next'
          prev := if ctr' + params.maxOooKeysOrDefault ≥ atIdx then
                    self.prev.add k params
                  else self.prev }
        atIdx params := by
  have hnot_ge : ¬ (ctr'.toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) := by omega
  rw [ChainEpochDirection.keyAdvanceLoop]
  simp only [hmore, ↓reduceDIte]
  split
  · rename_i p hp; rw [hnk] at hp; cases hp
  · rename_i n1 c1 k1 hok
    rw [hnk] at hok; cases hok
    simp only [hnot_ge, ↓reduceIte]

/-! ## 2. Main `ChainEpochDirection::keyAdvanceLoop` Theorem (`0x1c0 .. 0x268 -> 0x268`) -/

section KeyAdvanceLoopProof
attribute [local irreducible] spqrHkdfWith
attribute [local simp]
  nextKeyInternalUnifiedSpec_frameX16 nextKeyInternalUnifiedSpec_frameX30

set_option maxHeartbeats 400000 in
/-- Unified `ChainEpochDirection::keyAdvanceLoop` (`0x1c0 .. 0x268 -> 0x268`), parameterized over
arbitrary heap/block predicates, per-step and potential budgets `(nkiP, nkiS, resP, resS, stepP,
stepS, potP, potS)`, and step contracts `(hnki, hres4, hres32)`. -/
theorem recv_key_advance_loop_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {nkiConcatSN nkiHkdfSN nkiFreeSN : Nat}
    (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hHeap_mono : ∀ {p1 p2 s1 s2}, p2 ≤ p1 → s2 ≤ s1 → heap p1 s1 ⊢ heap p2 s2)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (nkiP nkiS resP resS stepP stepS : Nat)
    (hstepP : nkiP + resP + resP ≤ stepP) (hstepS : nkiS + resS + resS ≤ stepS)
    (potP potS : Nat → Nat)
    (spF sretPtr linkPtr nextPtr : BitVec 64)
    (idx : BitVec 32) (params : ChainParamsPB)
    (remBaseP remBaseS maxBase sb : Nat) (self1 : ChainEpochDirection)
    (rb0 : Carbon.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_nki : 176 + nkiConcatSN + nkiHkdfSN + nkiFreeSN ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hnki : ∀ (next : List (BitVec 8)) (ctr : BitVec 32) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
        (nextKeyInternalUnifiedSpec F heap nkiP nkiS (spF + 8#64) nextPtr (linkPtr + 0x68#64)
          next ctr pa sa nkiConcatSN nkiHkdfSN nkiFreeSN))
    (hres4 : ∀ (prevPtr0 : BitVec 64) (cap0 remExtraP remExtraS : Nat)
        (prevBs : List (BitVec 8)) (ctr' : BitVec 32) (rb : Carbon.MachineRegs),
      prevBs.length ≤ cap0 → cap0 < 2 ^ 63 → prevPtr0 ≠ 0#64 → prevPtr0.toNat + cap0 ≤ 2 ^ 64 →
      prevBs.length + 36 ≤ maxBase →
      rb.sp = spF → rb.x29 = spF + 0x30#64 →
      rb.x19 = sretPtr → rb.x20.truncate 32 = idx →
      rb.x21 = linkPtr + 0x68#64 → rb.x22 = linkPtr →
      rb.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault → rb.x24 = spF + 8#64 →
      RecvCsPreserved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr chainRecvKeyAtom.id + 0x1f0#64)
        (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
        (ctx ∗ regsOwn rb ∗ Carbon.StackBelow spF sb ∗
          ptsToU32 (spF + 8#64) .full ctr' ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr0 ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
          (if cap0 = 0 then emp
           else ptsTo prevPtr0 .full prevBs ∗
             ptsToUninit (prevPtr0 + BitVec.ofNat 64 prevBs.length) (cap0 - prevBs.length) ∗
             block prevPtr0 cap0) ∗
          heap (remExtraP + resP + potP cap0) (remExtraS + resS + potS cap0))
        (∃ₛ (cap1 : Nat) (prevPtr1 : BitVec 64) (rb1 : Carbon.MachineRegs),
          ⌜prevBs.length + 4 ≤ cap1 ∧ cap1 < 2 ^ 63 ∧ prevPtr1 ≠ 0#64 ∧
            prevPtr1.toNat + cap1 ≤ 2 ^ 64 ∧
            rb1.sp = spF ∧ rb1.x29 = spF + 0x30#64 ∧
            rb1.x1 = BitVec.ofNat 64 prevBs.length ∧
            rb1.x10 = BitVec.ofNat 64 cap1 ∧
            rb1.x19 = sretPtr ∧ rb1.x20.truncate 32 = idx ∧
            rb1.x21 = linkPtr + 0x68#64 ∧ rb1.x22 = linkPtr ∧
            rb1.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault ∧ rb1.x24 = spF + 8#64 ∧
            rb1.x25 = BitVec.zeroExtend 64 ctr' ∧
            RecvCsPreserved rb0 rb1⌝ ∗
          ctx ∗ regsOwn rb1 ∗ Carbon.StackBelow spF sb ∗
          ptsToU32 (spF + 8#64) .full ctr' ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
          ptsTo prevPtr1 .full prevBs ∗
          ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
          block prevPtr1 cap1 ∗
          heap (remExtraP + potP cap1) (remExtraS + potS cap1)))
    (hres32 : ∀ (prevPtr1 : BitVec 64) (cap1 remExtraP remExtraS : Nat)
        (prevBs : List (BitVec 8)) (ctr' : BitVec 32) (rb1 : Carbon.MachineRegs),
      prevBs.length + 4 ≤ cap1 → cap1 < 2 ^ 63 → prevPtr1 ≠ 0#64 → prevPtr1.toNat + cap1 ≤ 2 ^ 64 →
      prevBs.length + 36 ≤ maxBase →
      rb1.sp = spF → rb1.x29 = spF + 0x30#64 →
      rb1.x1 = BitVec.ofNat 64 prevBs.length → rb1.x10 = BitVec.ofNat 64 cap1 →
      rb1.x19 = sretPtr → rb1.x20.truncate 32 = idx →
      rb1.x21 = linkPtr + 0x68#64 → rb1.x22 = linkPtr →
      rb1.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault → rb1.x24 = spF + 8#64 →
      rb1.x25 = BitVec.zeroExtend 64 ctr' → RecvCsPreserved rb0 rb1 →
      ReachesAt onExit
        (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
        (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
        (ctx ∗ regsOwn rb1 ∗ Carbon.StackBelow spF sb ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
          ptsTo prevPtr1 .full prevBs ∗
          ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
          block prevPtr1 cap1 ∗
          heap (remExtraP + resP + potP cap1) (remExtraS + resS + potS cap1))
        (∃ₛ (cap2 : Nat) (prevPtr2 : BitVec 64) (rb2 : Carbon.MachineRegs),
          ⌜prevBs.length + 36 ≤ cap2 ∧ cap2 < 2 ^ 63 ∧ prevPtr2 ≠ 0#64 ∧
            prevPtr2.toNat + cap2 ≤ 2 ^ 64 ∧
            rb2.sp = spF ∧ rb2.x29 = spF + 0x30#64 ∧
            rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4) ∧ rb2.x9 = prevPtr2 ∧
            rb2.x19 = sretPtr ∧ rb2.x20.truncate 32 = idx ∧
            rb2.x21 = linkPtr + 0x68#64 ∧ rb2.x22 = linkPtr ∧
            rb2.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault ∧ rb2.x24 = spF + 8#64 ∧
            RecvCsPreserved rb0 rb2⌝ ∗
          ctx ∗ regsOwn rb2 ∗ Carbon.StackBelow spF sb ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
          ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
          ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
            (cap2 - (prevBs.length + 4)) ∗
          block prevPtr2 cap2 ∗
          heap (remExtraP + potP cap2) (remExtraS + potS cap2))) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection)
      (rb : Carbon.MachineRegs),
      self.ctr.toNat + 1 + steps = idx.toNat →
      self.next.length = 32 →
      self.prev.data.length + 36 * Nat.min steps params.maxOooKeysOrDefault.toNat ≤ maxBase →
      self.prev.data.length ≤ capP →
      capP < 2 ^ 63 →
      prevPtr ≠ 0#64 →
      prevPtr.toNat + capP ≤ 2 ^ 64 →
      ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) self idx params = .ok self1 →
      rb.sp = spF →
      rb.x29 = spF + 0x30#64 →
      rb.x8.truncate 32 = self.ctr →
      rb.x19 = sretPtr →
      rb.x20.truncate 32 = idx →
      rb.x21 = linkPtr + 0x68#64 →
      rb.x22 = linkPtr →
      rb.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault →
      rb.x24 = spF + 8#64 →
      RecvCsPreserved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
        (pl.atomAddr chainRecvKeyAtom.id + 0x268#64)
        (ctx ∗ regsOwn rb ∗ Carbon.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗
          (if capP = 0 then emp
           else ptsTo prevPtr .full self.prev.data ∗
             ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length)
               (capP - self.prev.data.length) ∗
             block prevPtr capP) ∗
          heap (remBaseP + stepP * steps + potP capP) (remBaseS + stepS * steps + potS capP))
        (∃ₛ (capP' : Nat) (prevPtr' : BitVec 64) (rbOut : Carbon.MachineRegs),
          ⌜self1.next.length = 32 ∧ self1.ctr.toNat + 1 = idx.toNat ∧
            self1.prev.data.length ≤ capP' ∧ capP' < 2 ^ 63 ∧
            prevPtr' ≠ 0#64 ∧ prevPtr'.toNat + capP' ≤ 2 ^ 64 ∧
            rbOut.sp = spF ∧ rbOut.x29 = spF + 0x30#64 ∧
            rbOut.x8.truncate 32 = self1.ctr ∧
            rbOut.x19 = sretPtr ∧ rbOut.x20.truncate 32 = idx ∧
            rbOut.x21 = linkPtr + 0x68#64 ∧ rbOut.x22 = linkPtr ∧
            rbOut.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault ∧
            RecvCsPreserved rb0 rbOut⌝ ∗
          ctx ∗ regsOwn rbOut ∗ Carbon.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self1.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
          (if capP' = 0 then emp
           else ptsTo prevPtr' .full self1.prev.data ∗
             ptsToUninit (prevPtr' + BitVec.ofNat 64 self1.prev.data.length)
               (capP' - self1.prev.data.length) ∗
             block prevPtr' capP') ∗
          heap remBaseP remBaseS) := by
  intro steps
  induction steps with
  | zero =>
    intro capP prevPtr self rb hsteps hnext_len _ hcap_le hcap_lt63 hp_ne hp_bnd
      hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 _ hsimd
    unfold ReachesAt
    have hdone : self = self1 := by
      rw [keyAdvanceLoop_done _ _ _ _ (by omega) (by omega)] at hloop
      exact Except.ok.inj hloop
    subst hdone
    let w8Full := rb.x8; let w20Full := rb.x20
    have hw8_tr : w8Full.truncate 32 = self.ctr := hx8
    have hw20_tr : w20Full.truncate 32 = idx := hx20
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretPtr, x20 := w20Full,
        x21 := linkPtr + 0x68#64, x22 := linkPtr,
        x23 := BitVec.zeroExtend 64 params.maxOooKeysOrDefault } := by
      cases rb; dsimp only [w8Full, w20Full] at *
      simp only [hsp, hx29, hx19, hx21, hx22, hx23]
    conv in regsOwn rb => rw [hrb]
    have hls_exit :
        decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + BitVec.truncate 32 1#64) = true := by
      rw [hw20_tr, hw8_tr, decide_eq_true_iff, BitVec.le_def, BitVec.toNat_add,
        show (BitVec.truncate 32 1#64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := idx.isLt; omega)]; omega
    sym_steps to 0x268
    sep_rw [hHeap_mono (p1 := remBaseP + stepP * 0 + potP capP) (p2 := remBaseP)
      (s1 := remBaseS + stepS * 0 + potS capP) (s2 := remBaseS) (by omega) (by omega)]
    sym_bind_regs rbOut; apply reachesAt_done rfl
    sym_pack_post [capP, prevPtr, rbOut]
  | succ steps' ih =>
    intro capP prevPtr self rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
      hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
    unfold ReachesAt
    have hven_nki := hpl.ven_recv_nki1
    have hmore : self.ctr.toNat + 1 < idx.toNat := by omega
    have hctr_ne : self.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
    let w8Full := rb.x8; let w20Full := rb.x20
    have hw8_tr : w8Full.truncate 32 = self.ctr := hx8
    have hw20_tr : w20Full.truncate 32 = idx := hx20
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretPtr, x20 := w20Full,
        x21 := linkPtr + 0x68#64, x22 := linkPtr,
        x23 := BitVec.zeroExtend 64 params.maxOooKeysOrDefault, x24 := spF + 8#64 } := by
      cases rb; dsimp only [w8Full, w20Full] at *
      simp only [hsp, hx29, hx19, hx21, hx22, hx23, hx24]
    conv in regsOwn rb => rw [hrb]
    have hls_cont :
        decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + BitVec.truncate 32 1#64) = false := by
      rw [hw20_tr, hw8_tr, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add,
        show (BitVec.truncate 32 1#64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := idx.isLt; omega)]; omega
    have hpa1 : nkiP ≤ remBaseP + stepP * (steps' + 1) + potP capP := by
      rw [Nat.mul_succ]; omega
    have hsa1 : nkiS ≤ remBaseS + stepS * (steps' + 1) + potS capP := by
      rw [Nat.mul_succ]; omega
    have houtPair_bnd : (spF + 8#64).toNat + 36 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 36) (by omega)
    have hctrPtr_bnd : (linkPtr + 0x68#64).toNat + 4 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 104) (n2 := 4) (by omega)
    sym_steps to 0x1d8
    sym_call (hnki self.next self.ctr
      (remBaseP + stepP * (steps' + 1) + potP capP)
      (remBaseS + stepS * (steps' + 1) + potS capP))
    sym_open_inv as ⟨hnk_eq, hnext'_len, houtKey_len⟩
    let ctr' := self.ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) self.next
      (toBEBytes 4 ctr' ++ chainNextInfo) 64
    let next' := genr8r.take 32
    let outKey := (genr8r.drop 32).take 32
    change outKey.length = 32 at houtKey_len
    have hctr'_toNat : ctr'.toNat = self.ctr.toNat + 1 := by
      dsimp only [ctr']
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
    have hno_ovf : ctr'.toNat + params.maxOooKeysOrDefault.toNat < 2 ^ 32 := by
      by_contra hovf
      dsimp only [ctr'] at hovf
      rw [ChainEpochDirection.keyAdvanceLoop] at hloop
      simp only [hmore, ↓reduceDIte] at hloop
      split at hloop
      · rename_i p hp; rw [hnk_eq] at hp; cases hp
      · rename_i n1 c1 k1 hok
        rw [hnk_eq] at hok; cases hok
        have hovf' : (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32 := by omega
        simp only [hovf', ↓reduceIte] at hloop; cases hloop
    have hloop' : ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F)
        { ctr := ctr'
          next := next'
          prev := if ctr' + params.maxOooKeysOrDefault ≥ idx then
                    self.prev.add (ctr', outKey) params
                  else self.prev }
        idx params = .ok self1 := by
      have hstep_eq := keyAdvanceLoop_step _ _ idx params hmore hnk_eq
        (by dsimp only [ctr'] at hno_ovf; exact hno_ovf)
      rw [hstep_eq] at hloop
      simpa only [ctr', next', outKey, genr8r, List.replicate] using hloop
    have hadds_no_carry :
        decide (4294967296 ≤ (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat) = false := by
      rw [decide_eq_false_iff_not]; dsimp only [ctr'] at hno_ovf; omega
    sym_steps to 0x1ec
    by_cases hkeep : ctr' + params.maxOooKeysOrDefault ≥ idx
    · have hkeep_nat : idx.toNat ≤ ctr'.toNat + params.maxOooKeysOrDefault.toNat := by
        dsimp only [GE.ge] at hkeep
        rw [BitVec.le_def, BitVec.toNat_add, Nat.mod_eq_of_lt hno_ovf] at hkeep
        exact hkeep
      have hsteps_le_ooo : steps' + 1 ≤ params.maxOooKeysOrDefault.toNat := by omega
      have hmin_succ : Nat.min (steps' + 1) params.maxOooKeysOrDefault.toNat = steps' + 1 :=
        Nat.min_eq_left hsteps_le_ooo
      have hmin_cur : Nat.min steps' params.maxOooKeysOrDefault.toNat = steps' :=
        Nat.min_eq_left (by omega)
      have hlo_false :
          decide (self.ctr + 1#32 + params.maxOooKeysOrDefault < w20Full.truncate 32) = false := by
        dsimp only [ctr'] at hkeep; rw [hw20_tr, decide_eq_false_iff_not]; bv_omega
      sym_steps to 0x1f0; sym_bind_regs rb1f0
      sep_rw [hHeap_mono
        (p1 := remBaseP + stepP * (steps' + 1) + potP capP - nkiP)
        (p2 := (remBaseP + stepP * steps' + resP) + resP + potP capP)
        (s1 := remBaseS + stepS * (steps' + 1) + potS capP - nkiS)
        (s2 := (remBaseS + stepS * steps' + resS) + resS + potS capP)
        (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ]; omega)]
      have hcall4 := hres4 prevPtr capP (remBaseP + stepP * steps' + resP)
        (remBaseS + stepS * steps' + resS) self.prev.data ctr' rb1f0
        hcap_le hcap_lt63 hp_ne hp_bnd (by rw [hmin_succ] at hbase; omega)
        rfl rfl rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hcall4 ?_
      sym_open_inv as ⟨cap1, prevPtr1, rb208, hcap1_ge4, hcap1_lt63, hp1_ne, hp1_bnd,
        hsp1, hx29_1, hx1_1, hx10_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1,
        hsimd1⟩
      have hcall32 := hres32 prevPtr1 cap1 (remBaseP + stepP * steps') (remBaseS + stepS * steps')
        self.prev.data ctr' rb208 hcap1_ge4 hcap1_lt63 hp1_ne hp1_bnd
        (by rw [hmin_succ] at hbase; omega)
        hsp1 hx29_1 hx1_1 hx10_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hsimd1
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hcall32 ?_
      sym_open_inv as ⟨cap2, prevPtr2, rb198, hcap2_ge36, hcap2_lt63, hp2_ne, hp2_bnd,
        hsp2, hx29_2, hx8_2, hx9_2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hsimd2⟩
      have hw32 := recv_prev_write32_gen (onExit := onExit) block hcode spF sretPtr linkPtr prevPtr2 cap2
        self.prev.data outKey ctr' idx params.maxOooKeysOrDefault rb0 rb198
        hsp_al hsp_bnd hlink_bnd hcap2_ge36 hcap2_lt63 hp2_bnd houtKey_len
        (by omega) hsp2 hx29_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hsimd2
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hw32 ?_
      sym_open_inv as ⟨rb1c0, hsp3, hx29_3, hx8_3, hx19_3, hx20_3, hx21_3, hx22_3,
        hx23_3, hx24_3, hsimd3⟩
      simp only [hkeep, ↓reduceIte] at hloop'
      have hc2_ne : cap2 ≠ 0 := by omega
      have hadd_len : (self.prev.add (ctr', outKey) params).data.length =
          self.prev.data.length + 36 := by
        dsimp only [KeyHistory.add]
        rw [List.length_append, List.length_append, length_toBEBytes, houtKey_len]
      have hih := ih cap2 prevPtr2
        { ctr := ctr', next := next', prev := self.prev.add (ctr', outKey) params } rb1c0
        (by dsimp only; omega) hnext'_len
        (by dsimp only; rw [hadd_len, hmin_cur]; rw [hmin_succ] at hbase; omega)
        (by dsimp only; rw [hadd_len]; exact hcap2_ge36)
        hcap2_lt63 hp2_ne hp2_bnd
        hloop' hsp3 hx29_3 hx8_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hsimd3
      refine Reaches.mono_pre ?_ hih
      dsimp only [KeyHistory.add]; simp only [hc2_ne, ite_false]
      rw [show (self.prev.data ++ toBEBytes 4 ctr' ++ outKey).length =
          self.prev.data.length + 36 from hadd_len]
      sep_cancel
    · have hlo_true :
          decide (self.ctr + 1#32 + params.maxOooKeysOrDefault < w20Full.truncate 32) = true := by
        dsimp only [ctr'] at hkeep; rw [hw20_tr, decide_eq_true_iff]; bv_omega
      have hcmn_false : (self.ctr + 1#32 + BitVec.truncate 32 1#64 == 0#32) = false :=
        add_one_32_beq_zero_false
          (ctr_ne_max_of_lt (idx := idx) (by dsimp only [ctr'] at hctr'_toNat; omega))
      sym_steps to 0x1c0
      refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (spF + 12#64) 32 (by sep_frame; exact Entails.rfl) houtKey_len ?_
      refine reaches_merge_uninit (spF + 8#64) 4 32 (by decide)
        (by
          rw [show spF + 8#64 + BitVec.ofNat 64 4 = spF + 12#64 from addr_add_nat_add spF 8 4]
          sep_frame; exact Entails.rfl) ?_
      sep_rw [hHeap_mono
        (p1 := remBaseP + stepP * (steps' + 1) + potP capP - nkiP)
        (p2 := remBaseP + stepP * steps' + potP capP)
        (s1 := remBaseS + stepS * (steps' + 1) + potS capP - nkiS)
        (s2 := remBaseS + stepS * steps' + potS capP)
        (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ]; omega)]
      simp only [hkeep, ↓reduceIte] at hloop'
      have hmin_mono : Nat.min steps' params.maxOooKeysOrDefault.toNat ≤
          Nat.min (steps' + 1) params.maxOooKeysOrDefault.toNat :=
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.le_succ _), Nat.min_le_right _ _⟩
      sym_bind_regs rb1c0
      have hih := ih capP prevPtr { ctr := ctr', next := next', prev := self.prev } rb1c0
        (by dsimp only; omega) hnext'_len
        (by dsimp only; have := Nat.mul_le_mul_left 36 hmin_mono; omega)
        hcap_le hcap_lt63 hp_ne hp_bnd
        hloop' rfl rfl (by dsimp only [rb1c0, ctr']; simp) rfl hw20_tr rfl rfl rfl rfl
        (by by_recv_cs)
      exact Reaches.mono_pre (by sep_cancel) hih

/-- Executes `ChainEpochDirection::keyAdvanceLoop` (`0x1c0 .. 0x268 -> 0x268`) over `steps`
intermediate key derivations (`self.ctr.toNat + 1 + steps = idx.toNat`). -/
theorem recv_key_advance_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {concatStackNeed hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat}
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
        (bs0 bs1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1
          bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (spF sretPtr linkPtr nextPtr : BitVec 64)
    (idx : BitVec 32) (params : ChainParamsPB)
    (maxBase maxCap sb : Nat) (self1 : ChainEpochDirection)
    (rb0 : Carbon.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_nki : 176 + concatStackNeed + hkdfStackNeed + freeStackNeed ≤ sb)
    (hsb_al : 112 + allocStackNeed ≤ sb)
    (hsb_re : 112 + reallocStackNeed ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection)
      (pa sa : Nat) (rb : Carbon.MachineRegs),
      self.ctr.toNat + 1 + steps = idx.toNat →
      self.next.length = 32 →
      self.prev.data.length + 36 * steps ≤ maxBase →
      self.prev.data.length ≤ capP →
      capP < 2 ^ 63 →
      prevPtr ≠ 0#64 →
      prevPtr.toNat + capP ≤ 2 ^ 64 →
      steps * recvStepPhys maxCap ≤ pa →
      steps * recvStepSlots ≤ sa →
      ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) self idx params = .ok self1 →
      rb.sp = spF →
      rb.x29 = spF + 0x30#64 →
      rb.x8.truncate 32 = self.ctr →
      rb.x19 = sretPtr →
      rb.x20.truncate 32 = idx →
      rb.x21 = linkPtr + 0x68#64 →
      rb.x22 = linkPtr →
      rb.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault →
      rb.x24 = spF + 8#64 →
      RecvCsPreserved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
        (pl.atomAddr chainRecvKeyAtom.id + 0x268#64)
        (ctx ∗ regsOwn rb ∗ Carbon.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗
          (if capP = 0 then emp
           else ptsTo prevPtr .full self.prev.data ∗
             ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length)
               (capP - self.prev.data.length) ∗
             m.Block prevPtr capP) ∗
          m.Heap pa sa)
        (∃ₛ (capP' : Nat) (prevPtr' : BitVec 64) (rbOut : Carbon.MachineRegs),
          ⌜self1.next.length = 32 ∧ self1.ctr.toNat + 1 = idx.toNat ∧
            self1.prev.data.length ≤ capP' ∧ capP' < 2 ^ 63 ∧
            prevPtr' ≠ 0#64 ∧ prevPtr'.toNat + capP' ≤ 2 ^ 64 ∧
            rbOut.sp = spF ∧ rbOut.x29 = spF + 0x30#64 ∧
            rbOut.x8.truncate 32 = self1.ctr ∧
            rbOut.x19 = sretPtr ∧ rbOut.x20.truncate 32 = idx ∧
            rbOut.x21 = linkPtr + 0x68#64 ∧ rbOut.x22 = linkPtr ∧
            rbOut.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault ∧
            RecvCsPreserved rb0 rbOut⌝ ∗
          ctx ∗ regsOwn rbOut ∗ Carbon.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self1.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
          (if capP' = 0 then emp
           else ptsTo prevPtr' .full self1.prev.data ∗
             ptsToUninit (prevPtr' + BitVec.ofNat 64 self1.prev.data.length)
               (capP' - self1.prev.data.length) ∗
             m.Block prevPtr' capP') ∗
          m.Heap (pa - steps * recvStepPhys maxCap) (sa - steps * recvStepSlots)) := by
  intro steps capP prevPtr self pa sa rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
    hpa hsa hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
  have hmain := recv_key_advance_loop_unified F m.Heap m.Block (fun h1 h2 => m.Heap_mono h1 h2)
    hpl hcode (mallocPhysCost 35) (mallocSlotsCost 35) (1081344 + maxCap) 36
    (recvStepPhys maxCap) recvStepSlots
    (by dsimp only [recvStepPhys]; omega) (by dsimp only [recvStepSlots]; omega)
    (fun _ => 0) (fun _ => 0) spF sretPtr linkPtr nextPtr idx params
    (pa - steps * recvStepPhys maxCap) (sa - steps * recvStepSlots) maxBase sb self1 rb0
    hsp_al hsp_bnd hsb_nki hlink_bnd hnext_bnd
    (fun next ctr p s =>
      next_key_internal_atom_ok F m (spF + 8#64) nextPtr (linkPtr + 0x68#64) next ctr p s
        concatStackNeed hkdfStackNeed freeStackNeed hpl hctx hro_cst32 hconcat hhkdf hdealloc)
    (fun prevPtr0 cap0 remP remS prevBs ctr' rb1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      simpa only [Nat.add_zero, Nat.add_sub_cancel] using
        recv_prev_reserve4 m hpl hctx hcode hshim halloc hrealloc spF sretPtr linkPtr prevPtr0
          cap0 maxBase maxCap (remP + (1081344 + maxCap)) (remS + 36) sb prevBs ctr' idx
          params.maxOooKeysOrDefault rb0 rb1 hsp_al hsp_bnd hsb_al hsb_re hlink_bnd
          h1 h2 h3 h4 h5 hmaxCap_eq hmaxCap_le (by omega) (by omega)
          h6 h7 h8 h9 h10 h11 h12 h13 h14)
    (fun prevPtr1 cap1 remP remS prevBs ctr' rb1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
      simpa only [Nat.add_zero, Nat.add_sub_cancel] using
        recv_prev_write4_reserve32 m hpl hctx hcode hrealloc spF sretPtr linkPtr prevPtr1
          cap1 maxBase maxCap (remP + (1081344 + maxCap)) (remS + 36) sb prevBs ctr' idx
          params.maxOooKeysOrDefault rb0 rb1 hsp_al hsb_re hlink_bnd
          h1 h2 h3 h4 h5 hmaxCap_eq hmaxCap_le (by omega) (by omega)
          h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17)
    steps capP prevPtr self rb hsteps hnext_len
    (by have hml : Nat.min steps params.maxOooKeysOrDefault.toNat ≤ steps := Nat.min_le_left _ _; omega)
    hcap_le hcap_lt63 hp_ne hp_bnd hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
  have hp_eq : pa - steps * recvStepPhys maxCap + recvStepPhys maxCap * steps + 0 = pa := by
    rw [Nat.mul_comm (recvStepPhys maxCap) steps]; omega
  have hs_eq : sa - steps * recvStepSlots + recvStepSlots * steps + 0 = sa := by
    rw [Nat.mul_comm recvStepSlots steps]; omega
  rw [hp_eq, hs_eq] at hmain
  exact hmain

end KeyAdvanceLoopProof

/-! ## 2. Entry Extraction, `csel` Arithmetic, & Spatial Reassembly Helpers for `Chain::recv_key` -/

section RecvKeyHelpers

open Carbon (AbiSpec sepExists_intro sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left)
open CryptoVerification.LibsignalSpqrV1 (Error ChainError ChainResult ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
  ChainEpochSliceOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (cst16Off100Atom)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt pack_vecDequeOwn_of_at)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (chainRecvKeyExcept chainRecvKeyPhysCost
  chainRecvKeySlotsCost csel_maxJump_eq csel_maxOoo_eq)

abbrev exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) :
    SepProp :=
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
    Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

theorem reaches_exactAbiPost {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre P : SepProp} {rb : Carbon.MachineRegs} {spec : AbiSpec}
    (hr : Reaches onExit pc Pre
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
        Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ P))
    (hpost : ∀ rb', P ⊢ spec.post rb rb') :
    Reaches onExit pc Pre (exactAbiPost rb spec) :=
  Reaches.mono_post (fun _ => sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb'))))) hr

theorem bv64_umulh_eq (a b : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) =
      BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  have hab : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  have h128 : a.toNat * b.toNat < 2 ^ 128 := by rwa [← Nat.pow_add] at hab
  have hd : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ 64) _ ▸ hab)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := a.toNat) (by have := a.isLt; omega),
    Nat.mod_eq_of_lt (a := b.toNat) (by have := b.isLt; omega),
    Nat.mod_eq_of_lt h128, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

theorem bv_umulh_div36_mul36_eq {n : Nat} (hn : n < 2 ^ 63) :
    let q := BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.ofNat 64 n) * 0xe38e38e38e38e38f#128) >>> 64) >>> 5
    ((q + (q <<< 3)) <<< 2) = BitVec.ofNat 64 ((n / 36) * 36) := by
  dsimp only
  rw [show (0xe38e38e38e38e38f#128 : BitVec 128) = BitVec.zeroExtend 128 0xe38e38e38e38e38f#64 by decide,
    bv64_umulh_eq]
  exact ChainRecvKeyPure.bv_div36_mul36_eq hn

theorem tr32_ze64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by simp

theorem csel64_maxJump_eq (params : ChainParamsPB)
    {inst : Decidable ((params.maxJump == BitVec.truncate 32 0#64) = true)} :
    @ite _ ((params.maxJump == BitVec.truncate 32 0#64) = true) inst
      (BitVec.zeroExtend 64 (BitVec.truncate 32 25000#64))
      (BitVec.zeroExtend 64 params.maxJump) = BitVec.zeroExtend 64 params.maxJumpOrDefault := by
  rw [← csel_maxJump_eq params]
  split <;> rename_i hc <;> rw [show BitVec.truncate 32 0#64 = 0#32 from rfl] at hc <;> simp [hc]

theorem csel64_maxOoo_eq (params : ChainParamsPB)
    {inst : Decidable ((params.maxOooKeys == BitVec.truncate 32 0#64) = true)} :
    @ite _ ((params.maxOooKeys == BitVec.truncate 32 0#64) = true) inst
      (BitVec.zeroExtend 64 (BitVec.truncate 32 2000#64))
      (BitVec.zeroExtend 64 params.maxOooKeys) =
        BitVec.zeroExtend 64 params.maxOooKeysOrDefault := by
  rw [← csel_maxOoo_eq params]
  split <;> rename_i hc <;> rw [show BitVec.truncate 32 0#64 = 0#32 from rfl] at hc <;> simp [hc]

private theorem keyAdvanceLoop_err_is_panic {hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn}
    {idx : BitVec 32} {params : ChainParamsPB} :
    ∀ (n : Nat) (s : ChainEpochDirection), idx.toNat - s.ctr.toNat ≤ n →
      ∀ {e}, ChainEpochDirection.keyAdvanceLoop hkdf s idx params = .error e → ∃ p, e = .panic p
  | 0, s, hle, e, h => by
    unfold ChainEpochDirection.keyAdvanceLoop at h
    simp only [show ¬ (s.ctr.toNat + 1 < idx.toNat) by omega, ↓reduceDIte] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | n + 1, s, hle, e, h => by
    unfold ChainEpochDirection.keyAdvanceLoop at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · rename_i hlt next' ctr' k hnk
        have hc := ChainEpochDirection.nextKeyInternal_ctr hkdf s.next next' s.ctr ctr' k hnk
        dsimp only at h; split at h
        · cases h; exact ⟨_, rfl⟩
        · exact keyAdvanceLoop_err_is_panic n _ (by dsimp only; omega) h
    · split at h <;> cases h; exact ⟨_, rfl⟩

private theorem keyAdvanceLoop_next_len32 {hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn}
    {self self1 : ChainEpochDirection} {idx : BitVec 32} {params : ChainParamsPB}
    (hloop : ChainEpochDirection.keyAdvanceLoop hkdf self idx params = .ok self1)
    (h1 : self1.next.length = 32) : self.next.length = 32 := by
  unfold ChainEpochDirection.keyAdvanceLoop at hloop; split at hloop
  · split at hloop; · cases hloop
    · rename_i next' ctr' k hnk; unfold ChainEpochDirection.nextKeyInternal at hnk
      by_cases hlen : self.next.length = 32; · exact hlen
      · simp [hlen] at hnk
  · split at hloop <;> cases hloop; exact h1

theorem recv_lt_extract {F : ShaState → List (BitVec 8) → ShaState}
    {ch : Chain} {epoch : BitVec 64} {idx : BitVec 32} {epochIndex : Nat} {link : ChainEpoch}
    (hne0 : (epoch == 0#64 && idx == 0#32) = false) (hepoch : ch.epochIdx epoch = .ok epochIndex)
    (hlink : ch.links[epochIndex]? = some link) (hlt : idx < link.recv.ctr)
    (hnoP : !(ch.recvKey (spqrHkdfWith F) epoch idx).isPanic) :
    link.recv.prev.data.length % 36 = 0 ∧
      idx.toNat + ch.params.maxOooKeysOrDefault.toNat < 2 ^ 32 ∧
      (¬ idx + ch.params.maxOooKeysOrDefault < link.recv.ctr →
        !(KeyHistory.getLoop link.recv.prev idx (toBEBytes 4 idx) ch.params 0).isPanic) := by
  unfold Chain.recvKey ChainEpochDirection.key KeyHistory.get KeyHistory.KEY_SIZE at hnoP
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, hepoch, ChainResult.ofError,
    Bind.bind, Except.bind, hlink, hlt, show (4 : Nat) + 32 = 36 from rfl] at hnoP
  have hmod : link.recv.prev.data.length % 36 = 0 := by
    by_contra hne; simp [bne_iff_ne.mpr hne, ChainResult.isPanic, ChainError.isPanic] at hnoP
  simp only [show (link.recv.prev.data.length % 36 != 0) = false by simp [hmod], Bool.false_eq_true, ↓reduceIte] at hnoP
  have hadd : idx.toNat + ch.params.maxOooKeysOrDefault.toNat < 2 ^ 32 := by
    by_contra hge
    have hge' : 4294967296 ≤ idx.toNat + ch.params.maxOooKeysOrDefault.toNat := by omega
    simp [GE.ge, show (2 ^ 32 : Nat) = 4294967296 from rfl, hge', ChainResult.isPanic, ChainError.isPanic] at hnoP
  simp only [show ¬ (idx.toNat + ch.params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) by omega, ↓reduceIte] at hnoP
  refine ⟨hmod, hadd, fun hntrim => ?_⟩
  simp only [hntrim, ↓reduceIte] at hnoP
  cases hg : KeyHistory.getLoop link.recv.prev idx (toBEBytes 4 idx) ch.params 0 with
  | ok _ => rfl
  | error e => cases e with
    | err _ => rfl
    | panic _ => simp [hg, ChainResult.isPanic, ChainError.isPanic] at hnoP

theorem recv_gt_extract {F : ShaState → List (BitVec 8) → ShaState}
    {ch : Chain} {epoch : BitVec 64} {idx : BitVec 32} {epochIndex : Nat} {link : ChainEpoch}
    (hne0 : (epoch == 0#64 && idx == 0#32) = false) (hepoch : ch.epochIdx epoch = .ok epochIndex)
    (hlink : ch.links[epochIndex]? = some link) (hgt : link.recv.ctr < idx)
    (hjump : ¬ (idx - link.recv.ctr > ch.params.maxJumpOrDefault))
    (hnoP : !(ch.recvKey (spqrHkdfWith F) epoch idx).isPanic) :
    let maxOoo := ch.params.maxOooKeysOrDefault
    let self0 := if idx > link.recv.ctr + maxOoo then { link.recv with prev := link.recv.prev.clear } else link.recv
    link.recv.ctr.toNat + maxOoo.toNat < 2 ^ 32 ∧
    ∃ (self1 : ChainEpochDirection) (prevGc : KeyHistory) (next' outKey : List (BitVec 8)) (ctr' : BitVec 32),
      self0.next.length = 32 ∧
      ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) self0 idx ch.params = .ok self1 ∧
      self1.prev.gc self1.ctr ch.params = .ok prevGc ∧
      ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr = .ok (next', ctr', (ctr', outKey)) ∧
      (∀ n' ok' c',
        ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr = .ok (n', c', (c', ok')) →
        chainRecvKeyExcept F ch epoch idx = .ok
          ({ ch with
               links := ch.links.set epochIndex
                 { link with recv := { ctr := c', next := n', prev := prevGc } } }, ok')) := by
  intro maxOoo self0
  have hlt_false : ¬ (idx < link.recv.ctr) := by bv_omega
  have heq_false : (idx == link.recv.ctr) = false := beq_false_of_ne (by intro h; subst h; exact BitVec.lt_irrefl _ hgt)
  have hrecv_eq : ch.recvKey (spqrHkdfWith F) epoch idx =
      (do let (recv', out) ← link.recv.key (spqrHkdfWith F) idx ch.params
          return ({ ch with links := ch.links.set epochIndex { link with recv := recv' } }, out)) := by
    unfold Chain.recvKey; simp [hne0, hepoch, hlink, ChainResult.ofError, Bind.bind, Except.bind]
  rw [hrecv_eq] at hnoP; unfold ChainEpochDirection.key at hnoP
  simp only [hlt_false, heq_false, Bool.false_eq_true, hjump, ↓reduceIte] at hnoP
  have hadd : link.recv.ctr.toNat + maxOoo.toNat < 2 ^ 32 := by
    by_contra hge
    have hge' : 4294967296 ≤ link.recv.ctr.toNat + ch.params.maxOooKeysOrDefault.toNat := by dsimp only [maxOoo] at hge; omega
    simp [GE.ge, show (2 ^ 32 : Nat) = 4294967296 from rfl, hge', ChainResult.isPanic, ChainError.isPanic] at hnoP
  have hnge : ¬ (link.recv.ctr.toNat + ch.params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) := by dsimp only [maxOoo] at hadd; omega
  have hself0_eq : (if idx > link.recv.ctr + ch.params.maxOooKeysOrDefault then
      ({ ctr := link.recv.ctr, next := link.recv.next, prev := link.recv.prev.clear } : ChainEpochDirection)
    else link.recv) = self0 := rfl
  simp only [hnge, ↓reduceIte, Bind.bind, Except.bind, hself0_eq] at hnoP
  refine ⟨hadd, ?_⟩
  match hloop : ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) self0 idx ch.params with
  | .error e =>
    obtain ⟨p, rfl⟩ := keyAdvanceLoop_err_is_panic (idx.toNat - self0.ctr.toNat) self0 (Nat.le_refl _) hloop
    rw [hloop] at hnoP; simp [ChainResult.isPanic, ChainError.isPanic] at hnoP
  | .ok self1 =>
    rw [hloop] at hnoP; dsimp only at hnoP
    match hgc : self1.prev.gc self1.ctr ch.params with
    | .error p => rw [hgc] at hnoP; simp [ChainResult.ofPanic, ChainResult.isPanic, ChainError.isPanic] at hnoP
    | .ok prevGc =>
      rw [hgc] at hnoP; dsimp only [ChainResult.ofPanic] at hnoP
      match hnki : ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr with
      | .error p => rw [hnki] at hnoP; simp [ChainResult.isPanic, ChainError.isPanic] at hnoP
      | .ok (next', ctr', ctr2, outKey) =>
        have hc_eq : ctr2 = ctr' := by
          unfold ChainEpochDirection.nextKeyInternal at hnki
          split at hnki <;> try cases hnki
          split at hnki <;> cases hnki; rfl
        subst ctr2
        have hn1_len : self1.next.length = 32 := by
          unfold ChainEpochDirection.nextKeyInternal at hnki
          by_cases h32 : self1.next.length = 32; · exact h32
          · simp [h32] at hnki
        refine ⟨self1, prevGc, next', outKey, ctr', keyAdvanceLoop_next_len32 hloop hn1_len,
          rfl, hgc, hnki, fun n' ok' c' hnki' => ?_⟩
        unfold chainRecvKeyExcept; rw [hrecv_eq]; unfold ChainEpochDirection.key
        simp only [hlt_false, heq_false, Bool.false_eq_true, hjump, hnge, ↓reduceIte,
          hself0_eq, hloop, hgc, hnki', ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem ord_cmp_u32_flags (idx ctr : BitVec 32) :
    let hiBit : BitVec 32 := if decide (ctr < idx) = true then 1#32 else 0#32
    let inv : BitVec 32 := if decide (ctr ≤ idx) = true then hiBit else ~~~0#32
    let w9 : BitVec 32 := inv &&& 0xff#32
    (idx = ctr → w9 = 0#32) ∧ (idx < ctr → w9 ≠ 0#32 ∧ w9 ≠ 1#32) ∧ (ctr < idx → w9 = 1#32) := by
  intro hiBit inv w9; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; dsimp only [w9, inv, hiBit]; simp
  · have hlt : decide (ctr < idx) = false := by rw [decide_eq_false_iff_not]; bv_omega
    have hle : decide (ctr ≤ idx) = false := by rw [decide_eq_false_iff_not]; bv_omega
    dsimp only [w9, inv, hiBit]; rw [hlt, hle]; decide
  · have hlt : decide (ctr < idx) = true := decide_eq_true h
    have hle : decide (ctr ≤ idx) = true := by rw [decide_eq_true_iff]; bv_omega
    dsimp only [w9, inv, hiBit]; rw [hlt, hle]; rfl

structure RecvCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (cs hs as_ rs fs : Nat) : Prop where
  hpl : SpqrChainPlacement pl
  hctx : ctx ⊢ SpqrChainCodeCtx pl
  hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl
  hro32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl
  hro16 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl
  hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs)
  hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs)
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_)
  hrealloc : ∀ oldPtr bs oldReq pa sa,
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs)
  hdealloc : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs)

structure RecvLinkCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) where
  (sretPtr selfPtr bufPtr linkPtr prevPtr : BitVec 64)
  (cap head epochIndex capP physAvail slotsAvail : Nat)
  ch : Chain
  targetLink : ChainEpoch
  epoch : BitVec 64
  idx : BitVec 32
  (padSelf padR : List (BitVec 8))
  Rfocus : SepProp
  rb0 : Carbon.MachineRegs
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_ge : 128 ≤ rb0.sp.toNat
  hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64
  hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64
  hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64
  hprev_le : targetLink.recv.prev.data.length ≤ capP
  hcapP_lt63 : capP < 2 ^ 63
  hprev_ne : prevPtr ≠ 0#64
  hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64
  hpadSelf : padSelf.length = 4
  hpadR : padR.length = 4
  hne0 : (epoch == 0#64 && idx == 0#32) = false
  hepoch_ok : ch.epochIdx epoch = .ok epochIndex
  hlink_ok : ch.links[epochIndex]? = some targetLink
  hphys : chainRecvKeyPhysCost ch epoch idx ≤ physAvail
  hslots : chainRecvKeySlotsCost ch epoch idx ≤ slotsAvail
  hrep_focus : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ Rfocus ⊢
    VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep')

@[expose] def RecvChainRest (block : BitVec 64 → Nat → SepProp)
    (selfPtr linkPtr : BitVec 64) (ch : Chain) (targetLink : ChainEpoch)
    (padSelf padR : List (BitVec 8)) (Rfocus : SepProp) : SepProp :=
  ChainEpochDirOwn block linkPtr .full targetLink.send ∗
  ptsTo (linkPtr + 0x6c#64) .full padR ∗ Rfocus ∗
  SpqrByteVecOwn block (selfPtr + 0x20#64) .full ch.nextRoot ∗
  ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
  ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
  ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
  ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (selfPtr + 0x54#64) .full padSelf

theorem repack_chainOwn_from_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m)
    (prev' : KeyHistory) (hp_le : prev'.data.length ≤ c.capP) :
    (SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full c.targetLink.recv.next ∗
      ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
      ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
      ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 prev'.data.length) ∗
      ptsToU32 (c.linkPtr + 0x68#64) .full c.targetLink.recv.ctr ∗
      (if c.capP = 0 then emp
       else ptsTo c.prevPtr .full prev'.data ∗
         ptsToUninit (c.prevPtr + BitVec.ofNat 64 prev'.data.length) (c.capP - prev'.data.length) ∗
         m.Block c.prevPtr c.capP) ∗
      RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus) ⊢
    ChainOwn m.Block c.selfPtr .full
      { c.ch with links := c.ch.links.set c.epochIndex
                    { c.targetLink with recv := { c.targetLink.recv with prev := prev' } } } := by
  have hprev_pack :
      (ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
        ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
        ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 prev'.data.length) ∗
        (if c.capP = 0 then emp else ptsTo c.prevPtr .full prev'.data ∗
           ptsToUninit (c.prevPtr + BitVec.ofNat 64 prev'.data.length) (c.capP - prev'.data.length) ∗ m.Block c.prevPtr c.capP)) ⊢
      SpqrByteVecOwn m.Block (c.linkPtr + 0x50#64) .full prev'.data := by
    unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ c.capP); apply Entails.trans _ (sepExists_intro _ c.prevPtr)
    refine Entails.trans ?_
      (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 80) (n2 := 24) (by have := c.hlink_bnd; omega),
        hp_le, c.hcapP_lt63, c.hprev_ne, c.hprev_bnd⟩ Entails.rfl)
    simp only [ite_true, addr_add_nat_add c.linkPtr 80 8, addr_add_nat_add c.linkPtr 80 16]; sep_perm
  have hce :
      (ChainEpochDirOwn m.Block c.linkPtr .full c.targetLink.send ∗
        SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full c.targetLink.recv.next ∗
        SpqrByteVecOwn m.Block (c.linkPtr + 0x50#64) .full prev'.data ∗
        ptsToU32 (c.linkPtr + 0x68#64) .full c.targetLink.recv.ctr ∗ ptsTo (c.linkPtr + 0x6c#64) .full c.padR) ⊢
      ChainEpochOwn m.Block c.linkPtr .full { c.targetLink with recv := { c.targetLink.recv with prev := prev' } } := by
    unfold ChainEpochOwn; dsimp only; refine Entails.trans ?_ (pure_sepConj_intro_left c.hlink_bnd Entails.rfl)
    refine sepConj_mono_right _ ?_; unfold ChainEpochDirOwn; apply Entails.trans _ (sepExists_intro _ c.padR)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨add_ofNat_bound (n1 := 56) (n2 := 56) c.hlink_bnd, c.hpadR⟩ Entails.rfl)
    rw [addr_add_nat_add c.linkPtr 56 24, addr_add_nat_add c.linkPtr 56 48, addr_add_nat_add c.linkPtr 56 52]
    dsimp only; sep_perm
  dsimp only [RecvChainRest]
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hprev_pack) ?_)
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hce) ?_)
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ (c.hrep_focus _)) ?_)
  refine Entails.trans (sepConj_mono_left _ (pack_vecDequeOwn_of_at m.Block c.selfPtr c.bufPtr c.cap c.head _)) ?_
  unfold ChainOwn; apply Entails.trans _ (sepExists_intro _ c.padSelf)
  exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨c.hself_bnd, c.hpadSelf⟩ Entails.rfl)

theorem chain_set_self_eq {ch : Chain} {epochIndex : Nat} {targetLink : ChainEpoch}
    (hlink_ok : ch.links[epochIndex]? = some targetLink) :
    { ch with links := ch.links.set epochIndex
                { targetLink with recv := { targetLink.recv with prev := targetLink.recv.prev } } } = ch := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hlink_ok
  cases ch; dsimp only at hlt hget ⊢; congr 1
  conv_rhs => rw [← List.set_getElem_self hlt]
  rw [hget]

@[expose] def VecDequeBody (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch) : SepProp :=
  if cap = 0 then emp
  else if head + links.length ≤ cap then
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
    (if Dfrac.full = .full then
       ptsToUninit bufPtr (head * 112) ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
         ((cap - (head + links.length)) * 112) ∗ block bufPtr (cap * 112)
     else emp)
  else
    let firstLen := cap - head; let wrapLen := links.length - firstLen
    ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (links.take firstLen) ∗
    ChainEpochSliceOwn block bufPtr .full (links.drop firstLen) ∗
    (if Dfrac.full = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
       block bufPtr (cap * 112)
     else emp)

theorem unpack_vecDequeAt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap head : Nat) (links : List ChainEpoch) :
    ∃ Body : SepProp,
      Body = VecDequeBody block bufPtr cap head links ∧
      VecDequeAt block hdrPtr bufPtr cap head links =
        (⌜hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
            (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧ bufPtr ≠ 0#64 ∧
            bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗ Body) ∧
      ((hdrPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
          (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64) →
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗ Body) ⊢
        VecDequeAt block hdrPtr bufPtr cap head links) :=
  ⟨_, rfl, rfl, fun h => pure_sepConj_intro_left h Entails.rfl⟩

end RecvKeyHelpers

end LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance
