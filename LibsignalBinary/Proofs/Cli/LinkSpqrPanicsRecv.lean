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
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.KeyHistory
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# Location-Aware SPQR `Chain::recv_key` Panic Contract (`Cli.LinkSpqrPanicsRecv`)

Proves `recvKey_panic_cases_of_chainOk`, `chainRecvKeyPhysCost_le_tight`, and
`chain_recv_key_panic_loc_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecv

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent
  SepProp StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil regsOwn)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rustAllocSym rdlAllocSpec
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rustReallocSym rdlReallocGrowSpec
  rdlReallocGrowSpec_frameX16 rdlReallocGrowSpec_frameX30 rustDeallocSym)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Direction ChainError ChainResult ChainParamsPB
  KeyHistory ChainEpochDirection Chain chainNextInfo spqrHkdfWith)
open CryptoVerification.SpqrV1Sync.ChainSync (dparams histEntry keyAt seedAt ChainOk recvDir_key)
open LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase (length_nextAt length_seedAt length_keyAt
  dparams_maxOoo dparams_maxJump)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight crcv_epochIdx_eq)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicConstAtSpec_frameX16 panicConstAtSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom
  cst32Off0Atom SpqrChainPlacement SpqrChainCodeCtx sliceConcat2CallSpec
  sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30 hkdfToSliceCallSpec
  hkdfToSliceCallSpec_frameX16 hkdfToSliceCallSpec_frameX30 vecDequeChainEpochOwn_eq_exists_cap
  add_ofNat_bound addr_add_nat_add length_toBEBytes)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_split_uninit reaches_join_ptsTo reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.KeyHistory (nextKeyInternalSpec_frameX16
  nextKeyInternalSpec_frameX30 next_key_internal_atom_ok add_one_32_beq_zero_false)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (vecDequeWithCap_eq_exists_at vecDequeAt_focus_nth mvn_add_epochIdx)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (recvMaxCap recvStepPhys recvStepSlots
  chainRecvKeyPhysCost chainRecvKeySlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt
  recv_prev_reserve4 recv_prev_write4_reserve32 recv_prev_write32)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (bv_umulh_div36_mul36_eq tr32_ze64
  csel64_maxJump_eq csel64_maxOoo_eq ord_cmp_u32_flags VecDequeBody unpack_vecDequeAt)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail (CalleeSavedSlotsRecv128)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx
  panicConstAddAt_of_loc' cliSpqrPanic_loc_contexts reaches_false_of_call)

attribute [local simp] panicConstAtSpec_frameX16 panicConstAtSpec_frameX30
  sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30 hkdfToSliceCallSpec_frameX16
  hkdfToSliceCallSpec_frameX30 rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rdlReallocGrowSpec_frameX16 rdlReallocGrowSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30 nextKeyInternalSpec_frameX16
  nextKeyInternalSpec_frameX30

/-! ## 1. Pure Decomposition & Tight Cost Bounds for `Chain.recvKey` -/

private theorem histRepr_mod36 {F : ShaCompress} {seed : List (BitVec 8)} {S : Finset Nat}
    {h : KeyHistory} (hrepr : CryptoVerification.SpqrV1Sync.ChainSync.HistRepr F seed S h) :
    h.data.length % 36 = 0 := by
  rcases hrepr with ⟨L, _, _, hdata⟩
  have hent : ∀ j, (histEntry j (keyAt F seed (j - 1))).length = 36 := fun j => by
    unfold histEntry; rw [List.length_append, length_toBEBytes, length_keyAt]
  have hlen : ∀ xs : List Nat, (xs.map fun j => histEntry j (keyAt F seed (j - 1))).flatten.length = 36 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons j ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [hent j, ih]; omega
  rw [hdata, hlen L]; omega

private theorem getLoop_isPanic_false (self : KeyHistory) (atIdx : BitVec 32)
    (want : List (BitVec 8)) (params : ChainParamsPB) :
    ∀ (n i : Nat), self.data.length - i ≤ n → (KeyHistory.getLoop self atIdx want params i).isPanic = false
  | 0, i, h => by
    rw [KeyHistory.getLoop]; simp [show ¬ (i < self.data.length) by omega, ChainResult.isPanic, ChainError.isPanic]
  | n + 1, i, h => by
    rw [KeyHistory.getLoop]
    by_cases hi : i < self.data.length
    · simp only [hi, ↓reduceDIte]
      split <;> [rfl; exact getLoop_isPanic_false self atIdx want params n (i + KeyHistory.KEY_SIZE)
        (by simp [KeyHistory.KEY_SIZE]; omega)]
    · simp [hi, ChainResult.isPanic, ChainError.isPanic]

/-- Exhaustive classification of `Chain.recvKey` panics under `ChainOk` and `RecvSmallTight`. -/
theorem recvKey_panic_cases_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain} {epoch : Epoch} {idx : BitVec 32}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (hp : (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true) :
    (epoch == 0#64 && idx == 0#32) = false ∧ ch.params = dparams ∧
    ∃ epochIndex targetLink,
      ch.epochIdx epoch = .ok epochIndex ∧ ch.links[epochIndex]? = some targetLink ∧
      targetLink.recv.next.length = 32 ∧ targetLink.recv.prev.data.length % 36 = 0 ∧
      targetLink.recv.prev.data.length ≤ 79236 ∧
      ((idx < targetLink.recv.ctr ∧ 2 ^ 32 ≤ 2000 + idx.toNat) ∨
       (targetLink.recv.ctr < idx ∧ idx - targetLink.recv.ctr ≤ 25000#32 ∧
         (2 ^ 32 ≤ targetLink.recv.ctr.toNat + 2000 ∨
          (targetLink.recv.ctr.toNat + 2000 < 2 ^ 32 ∧ 2 ^ 32 - 2001 < idx.toNat - 1)))) := by
  unfold Chain.recvKey at hp
  by_cases he0 : (epoch == 0#64 && idx == 0#32) = true
  · simp [he0, ChainResult.isPanic] at hp
  · have hne0 : (epoch == 0#64 && idx == 0#32) = false := Bool.eq_false_iff.mpr he0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hp
    rcases heidx : ch.epochIdx epoch with e | epochIndex
    · simp [heidx, ChainResult.ofError, Bind.bind, Except.bind, ChainResult.isPanic, ChainError.isPanic] at hp
    · obtain ⟨hlo, hhi, hidx_eq⟩ := crcv_epochIdx_eq hok.hsend_le hok.hlen heidx
      obtain ⟨targetLink, hlink_ok, hrok⟩ := hok.hrecvDir epoch.toNat hlo hhi
      rw [← hidx_eq] at hlink_ok
      let seed := seedAt F authKey secret dir.switch epoch.toNat
      have hseed : seed.length = 32 := length_seedAt F authKey secret dir.switch epoch.toNat
      have hnext32 : targetLink.recv.next.length = 32 := hrok.hnext ▸ length_nextAt F seed hseed _
      obtain ⟨S, hrepr, hS_sub, _⟩ := hrok.hprev
      have hmod36 := histRepr_mod36 hrepr
      refine ⟨hne0, hok.hparams, epochIndex, targetLink, rfl, hlink_ok, hnext32, hmod36,
        hsmall targetLink (List.mem_of_getElem? hlink_ok), ?_⟩
      simp only [heidx, hlink_ok, hok.hparams, ChainResult.ofError, Bind.bind, Except.bind] at hp
      have hp0 := hp
      unfold ChainEpochDirection.key at hp
      by_cases hlt : idx < targetLink.recv.ctr
      · simp only [hlt, ↓reduceIte] at hp; unfold KeyHistory.get at hp
        rw [show (targetLink.recv.prev.data.length % KeyHistory.KEY_SIZE != 0) = false by
          simp [KeyHistory.KEY_SIZE, hmod36]] at hp
        dsimp only [Bool.false_eq_true, ↓reduceIte] at hp; rw [dparams_maxOoo] at hp
        by_cases hovf : idx.toNat + (2000#32 : BitVec 32).toNat ≥ 2 ^ 32
        · exact Or.inl ⟨hlt, by change idx.toNat + 2000 ≥ 2 ^ 32 at hovf; omega⟩
        · exfalso; simp only [hovf, ↓reduceIte] at hp
          by_cases htrim : idx + 2000#32 < targetLink.recv.ctr
          · simp [htrim, Bind.bind, Except.bind, ChainResult.isPanic, ChainError.isPanic] at hp
          · simp only [htrim, ↓reduceIte] at hp
            cases hgl : KeyHistory.getLoop targetLink.recv.prev idx (toBEBytes 4 idx) dparams 0 with
            | ok _ => simp [hgl, Bind.bind, Except.bind, Pure.pure, Except.pure, ChainResult.isPanic] at hp
            | error e =>
              have hgp := getLoop_isPanic_false targetLink.recv.prev idx (toBEBytes 4 idx) dparams
                targetLink.recv.prev.data.length 0 (Nat.le_refl _)
              simp only [hgl, ChainResult.isPanic] at hgp
              simp only [hgl, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, ChainResult.isPanic] at hp
              exact absurd hp (by rw [hgp]; decide)
      · simp only [hlt, ↓reduceIte] at hp
        by_cases heq : (idx == targetLink.recv.ctr) = true
        · simp [heq, ChainResult.isPanic, ChainError.isPanic] at hp
        · have hgt : targetLink.recv.ctr < idx := by
            have hne : idx.toNat ≠ targetLink.recv.ctr.toNat := fun h => heq (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
            rw [BitVec.lt_def] at hlt ⊢; omega
          simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte, dparams_maxJump] at hp
          by_cases hjump : idx - targetLink.recv.ctr > 25000#32
          · simp [hjump, ChainResult.isPanic, ChainError.isPanic] at hp
          · have hjump_bv : idx - targetLink.recv.ctr ≤ 25000#32 := by
              dsimp only [GT.gt] at hjump; rw [BitVec.lt_def] at hjump; rw [BitVec.le_def]; omega
            refine Or.inr ⟨hgt, hjump_bv, ?_⟩
            by_cases hovf2 : targetLink.recv.ctr.toNat + 2000 ≥ 2 ^ 32
            · exact Or.inl hovf2
            · refine Or.inr ⟨by omega, ?_⟩; by_contra hle_hi
              have hgt_nat : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt
              have hjump_nat : idx.toNat - targetLink.recv.ctr.toNat ≤ 25000 := by
                have h := hjump_bv; rwa [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt)] at h
              have hnew : idx.toNat ∉ recvSet epoch.toNat := fun hm => by
                have hsup := Finset.le_sup (f := id) hm; dsimp only [id] at hsup; rw [← hrok.hctr] at hsup; omega
              obtain ⟨_, hkey_ok, _⟩ := recvDir_key F seed hseed (recvSet epoch.toNat) targetLink.recv
                hrok idx.toNat (by omega) hnew (fun _ => by rw [← hrok.hctr]; exact hjump_nat)
                (fun hlt' => by rw [← hrok.hctr] at hlt'; omega) (by omega) (by rw [← hrok.hctr]; omega)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hkey_ok
              simp [hkey_ok, Pure.pure, Except.pure, ChainResult.isPanic] at hp0

/-- Concrete upper bounds on `chainRecvKeyPhysCost` and `chainRecvKeySlotsCost` under `ChainOk`. -/
theorem chainRecvKeyPhysCost_le_tight {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain} (epoch : Epoch) (idx : BitVec 32)
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch) :
    chainRecvKeyPhysCost ch epoch idx ≤
      25000 * recvStepPhys 1958472 + mallocPhysCost 35 + mallocPhysCost 32 ∧
    chainRecvKeySlotsCost ch epoch idx ≤
      25000 * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32 := by
  unfold chainRecvKeyPhysCost chainRecvKeySlotsCost
  by_cases he0 : (epoch == 0#64 && idx == 0#32) = true
  · simp only [he0, ↓reduceIte]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simp only [he0, Bool.false_eq_true, ↓reduceIte]
    rcases heidx : ch.epochIdx epoch with _ | epochIndex <;> dsimp only
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · rcases hlink : ch.links[epochIndex]? with _ | link <;> dsimp only
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · by_cases hlt : idx < link.recv.ctr
        · simp only [hlt, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (idx == link.recv.ctr) = true
          · simp only [heq, ↓reduceIte]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases hjump : idx - link.recv.ctr > ch.params.maxJumpOrDefault
            · simp only [hjump, ↓reduceIte]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
            · simp only [hjump, ↓reduceIte]
              have hgt : link.recv.ctr < idx := by
                have hne : idx.toNat ≠ link.recv.ctr.toNat := fun h => heq (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
                rw [BitVec.lt_def] at hlt ⊢; omega
              rw [hok.hparams, dparams_maxJump] at hjump
              have hsub_le : idx.toNat - link.recv.ctr.toNat ≤ 25000 := by
                have hle_bv : idx - link.recv.ctr ≤ 25000#32 := by
                  dsimp only [GT.gt] at hjump; rw [BitVec.lt_def] at hjump; rw [BitVec.le_def]; omega
                rwa [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt)] at hle_bv
              have hp79 := hsmall link (List.mem_of_getElem? hlink)
              have hstep_le : recvStepPhys (recvMaxCap link idx) ≤ recvStepPhys 1958472 := by
                unfold recvStepPhys recvMaxCap
                have : Nat.max (2 * (link.recv.prev.data.length + 36 * (idx.toNat - link.recv.ctr.toNat))) 8 ≤ 1958472 := by
                  rw [Nat.max_le]; omega
                omega
              exact ⟨by have := Nat.mul_le_mul hsub_le hstep_le; omega,
                by have := Nat.mul_le_mul_right recvStepSlots hsub_le; omega⟩

/-! ## 2. `chainRecvKeyPanicSpec` & `chain_recv_key_panic_loc_ok` -/

/-- AAPCS64 panic contract for `chainRecvKeyAtom` (`Chain::recv_key`). -/
@[expose] def chainRecvKeyPanicSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3.truncate 32 = idx ∧
      sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧
      chainRecvKeyPhysCost ch epoch idx ≤ pa ∧ chainRecvKeySlotsCost ch epoch idx ≤ sa⌝ ∗
    ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem chainRecvKeyPanicSpec_frameX16 (F : ShaCompress) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (sr sf : BitVec 64) (ch : Chain) (ep : BitVec 64)
    (i : BitVec 32) (ap : SepProp) (pa sa sn : Nat) :
    (chainRecvKeyPanicSpec F h b sr sf ch ep i ap pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem chainRecvKeyPanicSpec_frameX30 (F : ShaCompress) (h : Nat → Nat → SepProp)
    (b : BitVec 64 → Nat → SepProp) (sr sf : BitVec 64) (ch : Chain) (ep : BitVec 64)
    (i : BitVec 32) (ap : SepProp) (pa sa sn : Nat) :
    (chainRecvKeyPanicSpec F h b sr sf ch ep i ap pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local irreducible] spqrHkdfWith

private theorem x9_cmp_norm (ctr idx : BitVec 32) (w20Full : BitVec 64) (hw20 : w20Full.truncate 32 = idx) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if decide (ctr ≤ BitVec.truncate 32 w20Full) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (BitVec.truncate 32 w20Full ≤ ctr) = true
          then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
      else 18446744073709551615#64)) &&& 1095216660735#64) =
      BitVec.zeroExtend 64 ((if decide (ctr ≤ idx) = true then
        if decide (ctr < idx) = true then 1#32 else 0#32 else ~~~0#32) &&& 0xff#32) := by
  rw [hw20]
  by_cases h1 : ctr ≤ idx
  · by_cases h2 : idx ≤ ctr
    · have hdlt : decide (ctr < idx) = false := by
        rw [decide_eq_false_iff_not, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega
      rw [decide_eq_true h1, decide_eq_true h2, hdlt]; rfl
    · have hdlt : decide (ctr < idx) = true := by
        rw [decide_eq_true_iff, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega
      rw [decide_eq_true h1, decide_eq_false h2, hdlt]; rfl
  · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

set_option maxHeartbeats 800000 in
private theorem recv_key_advance_panic_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_))
    (hrealloc : ∀ oldPtr bs oldReq pa sa,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs))
    (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (spF sretPtr linkPtr nextPtr : BitVec 64) (idx : BitVec 32) (maxBase maxCap sb : Nat) (rb0 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_pan : PANIC_HOOK_STACK ≤ sb) (hsb_nki : 176 + cs + hs + fs ≤ sb)
    (hsb_al : 112 + as_ ≤ sb) (hsb_re : 112 + rs ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64) (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap) (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ)
    (hovf_idx : 2 ^ 32 - 2001 < idx.toNat - 1) {post : BitVec 64 → SepProp} :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection)
      (pa sa : Nat) (R_extra : SepProp) (rb : MachineRegs),
      self.ctr.toNat + steps = 2 ^ 32 - 2001 → self.next.length = 32 →
      self.prev.data.length + 36 * steps ≤ maxBase → self.prev.data.length ≤ capP → capP < 2 ^ 63 →
      prevPtr ≠ 0#64 → prevPtr.toNat + capP ≤ 2 ^ 64 →
      steps * recvStepPhys maxCap + mallocPhysCost 35 ≤ pa →
      steps * recvStepSlots + mallocSlotsCost 35 ≤ sa →
      rb.sp = spF → rb.x29 = spF + 0x30#64 → rb.x8.truncate 32 = self.ctr →
      rb.x19 = sretPtr → rb.x20.truncate 32 = idx → rb.x21 = linkPtr + 0x68#64 →
      rb.x22 = linkPtr → rb.x23 = 2000#64 → rb.x24 = spF + 8#64 → RecvCsPreserved rb0 rb →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF sb ∗ ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self.next ∗ ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗
          (if capP = 0 then emp
           else ptsTo prevPtr .full self.prev.data ∗
             ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length)
               (capP - self.prev.data.length) ∗ m.Block prevPtr capP) ∗
          m.Heap pa sa ∗ abortPre ∗ R_extra) post := by
  have hven_nki := hpl.ven_recv_nki1
  have hven_166 := hpl_spqr.no_ven_recv_panic_166
  have hloc166 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.2.2.1
  have houtPair_bnd : (spF + 8#64).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 36) (by omega)
  have hctrPtr_bnd : (linkPtr + 0x68#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 104) (n2 := 4) (by omega)
  intro steps
  induction steps with
  | zero =>
    intro capP prevPtr self pa sa R_extra rb hsteps hnext_len _ _ _ _ _ hpa hsa
      hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 _ _
    have hctr_ne : self.ctr ≠ 0xffffffff#32 :=
      fun heq => absurd (congrArg BitVec.toNat heq) (by change self.ctr.toNat ≠ 4294967295; omega)
    let w8Full := rb.x8; let w20Full := rb.x20
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretPtr,
        x20 := w20Full, x21 := linkPtr + 0x68#64, x22 := linkPtr, x23 := 2000#64 } := by
      cases rb; dsimp only [w8Full, w20Full] at *; simp only [hsp, hx29, hx19, hx21, hx22, hx23]
    conv in regsOwn rb => rw [hrb]
    have hls_cont : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + BitVec.truncate 32 1#64) = false := by
      rw [hx20, hx8, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add,
        show (BitVec.truncate 32 1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := idx.isLt; omega)]; omega
    sym_steps to 0x1d8
    sym_call (next_key_internal_atom_ok F m (spF + 8#64) nextPtr (linkPtr + 0x68#64)
      self.next self.ctr pa sa cs hs fs hpl hctx hro_cst32 hconcat hhkdf hdealloc)
    sym_open_inv as ⟨_, _, _⟩
    have hctr'_nat : (self.ctr + 1#32).toNat = 2 ^ 32 - 2000 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hadds_carry : decide (4294967296 ≤ (self.ctr + 1#32).toNat + (BitVec.truncate 32 2000#64).toNat) = true := by
      rw [decide_eq_true_iff, hctr'_nat]; change 4294967296 ≤ (2 ^ 32 - 2000) + 2000; omega
    sym_steps to 0x4c0; sym_call (panicConstAddAt_of_loc' hloc166 hsb_pan hp); exact reaches_false_of_call
  | succ steps' ih =>
    intro capP prevPtr self pa sa R_extra rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
      hpa hsa hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 _
    have hctr_ne : self.ctr ≠ 0xffffffff#32 :=
      fun heq => absurd (congrArg BitVec.toNat heq) (by change self.ctr.toNat ≠ 4294967295; omega)
    let w8Full := rb.x8; let w20Full := rb.x20
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretPtr,
        x20 := w20Full, x21 := linkPtr + 0x68#64, x22 := linkPtr, x23 := 2000#64, x24 := spF + 8#64 } := by
      cases rb; dsimp only [w8Full, w20Full] at *; simp only [hsp, hx29, hx19, hx21, hx22, hx23, hx24]
    conv in regsOwn rb => rw [hrb]
    have hls_cont : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + BitVec.truncate 32 1#64) = false := by
      rw [hx20, hx8, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add,
        show (BitVec.truncate 32 1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := idx.isLt; omega)]; omega
    have hpa1 : mallocPhysCost 35 ≤ pa := by omega
    have hsa1 : mallocSlotsCost 35 ≤ sa := by omega
    sym_steps to 0x1d8
    sym_call (next_key_internal_atom_ok F m (spF + 8#64) nextPtr (linkPtr + 0x68#64)
      self.next self.ctr pa sa cs hs fs hpl hctx hro_cst32 hconcat hhkdf hdealloc)
    sym_open_inv as ⟨_, hnext'_len, houtKey_len⟩
    let ctr' := self.ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) self.next (toBEBytes 4 ctr' ++ chainNextInfo) 64
    let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
    change outKey.length = 32 at houtKey_len
    have hctr'_nat : ctr'.toNat = self.ctr.toNat + 1 := by
      dsimp only [ctr']; rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hadds_no_carry : decide (4294967296 ≤ (self.ctr + 1#32).toNat + (BitVec.truncate 32 2000#64).toNat) = false := by
      rw [decide_eq_false_iff_not]; dsimp only [ctr'] at hctr'_nat; rw [hctr'_nat]
      change ¬ (4294967296 ≤ self.ctr.toNat + 1 + 2000); omega
    have hx23_ooo : (2000#64 : BitVec 64) = BitVec.zeroExtend 64 dparams.maxOooKeysOrDefault := rfl
    sym_steps to 0x1ec
    by_cases hkeep : ctr' + 2000#32 ≥ idx
    · have hlo_false : decide (self.ctr + 1#32 + BitVec.truncate 32 2000#64 < w20Full.truncate 32) = false := by
        dsimp only [ctr'] at hkeep; rw [hx20, decide_eq_false_iff_not]; bv_omega
      sym_steps to 0x1f0; sym_bind_regs rb1f0
      have hres4 := recv_prev_reserve4 m hpl hctx hcode hshim halloc hrealloc spF sretPtr linkPtr prevPtr capP
        maxBase maxCap (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) sb self.prev.data ctr' idx
        dparams.maxOooKeysOrDefault rb0 rb1f0 hsp_al hsp_bnd hsb_al hsb_re hlink_bnd hcap_le hcap_lt63 hp_ne hp_bnd
        (by omega) hmaxCap_eq hmaxCap_le
        (by rw [Nat.succ_mul] at hpa; dsimp only [recvStepPhys] at hpa; omega)
        (by rw [Nat.succ_mul] at hsa; dsimp only [recvStepSlots] at hsa; omega)
        rfl rfl rfl hx20 rfl rfl hx23_ooo rfl (by by_recv_cs)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hres4 ?_
      sym_open_inv as ⟨cap1, prevPtr1, rb208, hcap1_ge4, hcap1_lt63, hp1_ne, hp1_bnd,
        hsp1, hx29_1, hx1_1, hx10_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hsimd1⟩
      have hres32 := recv_prev_write4_reserve32 m hpl hctx hcode hrealloc spF sretPtr linkPtr prevPtr1 cap1
        maxBase maxCap (pa - mallocPhysCost 35 - (1081344 + maxCap)) (sa - mallocSlotsCost 35 - 36) sb
        self.prev.data ctr' idx dparams.maxOooKeysOrDefault rb0 rb208 hsp_al hsb_re hlink_bnd
        hcap1_ge4 hcap1_lt63 hp1_ne hp1_bnd (by omega) hmaxCap_eq hmaxCap_le
        (by rw [Nat.succ_mul] at hpa; dsimp only [recvStepPhys] at hpa; omega)
        (by rw [Nat.succ_mul] at hsa; dsimp only [recvStepSlots] at hsa; omega)
        hsp1 hx29_1 hx1_1 hx10_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hsimd1
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hres32 ?_
      sym_open_inv as ⟨cap2, prevPtr2, rb198, hcap2_ge36, hcap2_lt63, hp2_ne, hp2_bnd,
        hsp2, hx29_2, hx8_2, hx9_2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hsimd2⟩
      have hw32 := recv_prev_write32 m hcode spF sretPtr linkPtr prevPtr2 cap2 self.prev.data outKey ctr' idx
        dparams.maxOooKeysOrDefault rb0 rb198 hsp_al hsp_bnd hlink_bnd hcap2_ge36 hcap2_lt63 hp2_bnd houtKey_len
        (by omega) hsp2 hx29_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hsimd2
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hw32 ?_
      sym_open_inv as ⟨rb1c0, hsp3, hx29_3, hx8_3, hx19_3, hx20_3, hx21_3, hx22_3, hx23_3, hx24_3, hsimd3⟩
      have hc2_ne : cap2 ≠ 0 := by omega
      rw [show pa - mallocPhysCost 35 - (1081344 + maxCap) - (1081344 + maxCap) = pa - recvStepPhys maxCap by
            dsimp only [recvStepPhys]; omega,
          show sa - mallocSlotsCost 35 - 36 - 36 = sa - recvStepSlots by dsimp only [recvStepSlots]; omega]
      have hadd_len : (self.prev.add (ctr', outKey) dparams).data.length = self.prev.data.length + 36 := by
        dsimp only [KeyHistory.add]; rw [List.length_append, List.length_append, length_toBEBytes, houtKey_len]
      have hih := ih cap2 prevPtr2 { ctr := ctr', next := next', prev := self.prev.add (ctr', outKey) dparams }
        (pa - recvStepPhys maxCap) (sa - recvStepSlots) R_extra rb1c0
        (by dsimp only; omega) hnext'_len (by rw [hadd_len]; omega) (by rw [hadd_len]; exact hcap2_ge36)
        hcap2_lt63 hp2_ne hp2_bnd (by rw [Nat.succ_mul] at hpa; omega) (by rw [Nat.succ_mul] at hsa; omega)
        hsp3 hx29_3 hx8_3 hx19_3 hx20_3 hx21_3 hx22_3 (hx23_3.trans hx23_ooo.symm) hx24_3 hsimd3
      refine Reaches.mono_pre ?_ hih
      dsimp only [KeyHistory.add]; simp only [hc2_ne, ite_false]
      rw [show (self.prev.data ++ toBEBytes 4 ctr' ++ outKey).length = self.prev.data.length + 36 from hadd_len]
      sep_cancel
    · have hlo_true : decide (self.ctr + 1#32 + BitVec.truncate 32 2000#64 < w20Full.truncate 32) = true := by
        dsimp only [ctr'] at hkeep; rw [hx20, decide_eq_true_iff]; bv_omega
      have hcmn_false : (self.ctr + 1#32 + BitVec.truncate 32 1#64 == 0#32) = false :=
        add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx) (by dsimp only [ctr'] at hctr'_nat; omega))
      sym_steps to 0x1c0
      refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (spF + 12#64) 32 (by sep_frame; exact Entails.rfl) houtKey_len ?_
      refine reaches_merge_uninit (spF + 8#64) 4 32 (by decide)
        (by rw [show spF + 8#64 + BitVec.ofNat 64 4 = spF + 12#64 from addr_add_nat_add spF 8 4]
            sep_frame; exact Entails.rfl) ?_
      have hhp : m.Heap (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) ⊢
          m.Heap (pa - recvStepPhys maxCap) (sa - recvStepSlots) := by
        dsimp only [recvStepPhys, recvStepSlots]; exact m.Heap_mono (by omega) (by omega)
      sep_rw [hhp]; sym_bind_regs rb1c0
      exact Reaches.mono_pre (by sep_cancel)
        (ih capP prevPtr { ctr := ctr', next := next', prev := self.prev }
          (pa - recvStepPhys maxCap) (sa - recvStepSlots) R_extra rb1c0
          (by dsimp only; omega) hnext'_len (by dsimp only; omega) hcap_le hcap_lt63 hp_ne hp_bnd
          (by rw [Nat.succ_mul] at hpa; omega) (by rw [Nat.succ_mul] at hsa; omega)
          rfl rfl (by dsimp only [rb1c0, ctr']; simp) rfl hx20 rfl rfl rfl rfl (by by_recv_cs))

set_option maxHeartbeats 1200000 in
/-- Location-aware `AbiCallOk` panic contract for `chainRecvKeyAtom` under `ChainOk` and
`RecvSmallTight`. -/
theorem chain_recv_key_panic_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {authKey : List (BitVec 8)} {dir : Direction}
    {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat}
    (F : ShaCompress) (m : MallocngIface onExit pl) (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa cs hs as_ rs fs sn : Nat)
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (hstack : Nat.max (128 + PANIC_HOOK_STACK) (304 + cs + hs + as_ + rs + fs) ≤ sn)
    (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa' sa',
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa' sa' cs))
    (hhkdf : ∀ pa' sa' dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa' sa') dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa' sa', AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa' sa' as_))
    (hrealloc : ∀ oldPtr bs oldReq pa' sa',
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa' sa' rs))
    (hdealloc : ∀ ptr req pa' sa',
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa' sa' fs))
    (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeyPanicSpec F m.Heap m.Block sretPtr selfPtr ch epoch idx abortPre pa sa sn) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  obtain ⟨hloc155, _, hloc164, _, _⟩ := cliSpqrPanic_loc_contexts hpl_spqr hro
  have hven155 := hpl_spqr.no_ven_recv_panic_155; have hven164 := hpl_spqr.no_ven_recv_panic_164
  obtain ⟨hstk1, hstk2⟩ := Nat.max_le.mp hstack
  have hsb_pan : PANIC_HOOK_STACK ≤ sn - 128 := by omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [chainRecvKeyPanicSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hpan, hphys, hslots⟩
  obtain ⟨hne0, hparams, epochIndex, targetLink, hepoch_ok, hlink_ok, hnext_len, hmod36, hp79, hcases⟩ :=
    recvKey_panic_cases_of_chainOk hok hsmall hpan
  clear hok hsmall hpan
  subst hx0 hx1 hx2; sym_stack_alloc 128
  have hsp_ge : 128 ≤ rb0.sp.toNat := by omega
  let spF := rb0.sp - 128#64; have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd48 : spF.toNat + 0x30 ≤ 2 ^ 64 := by omega
  sym_steps to 0x24
  have hor_idx : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) =
      BitVec.zeroExtend 64 idx := by simp
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx3_tr, hor_idx]
  have hpack_cs : (ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x48#64) 8 ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedSlotsRecv128 rb0 := by unfold CalleeSavedSlotsRecv128; dsimp only; sep_perm
  dsimp only [spF] at hpack_cs; sep_rw [hpack_cs]
  have hat40 : ∀ rb40 : MachineRegs,
      rb40.sp = spF → rb40.x29 = spF + 0x30#64 → rb40.x1 = rb0.x1 → rb40.x2 = rb0.x2 →
      rb40.x19 = rb0.x0 → rb40.x20.truncate 32 = idx → RecvCsPreserved rb0 rb40 →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
        (ctx ∗ regsOwn rb40 ∗ StackBelow spF (sn - 128) ∗ ptsToUninit spF 48 ∗
          CalleeSavedSlotsRecv128 rb0 ∗ ChainOwn m.Block rb0.x1 .full ch ∗
          ptsToUninit rb0.x0 0x20 ∗ m.Heap pa sa ∗ abortPre)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp sn ∗ ⌜False⌝) := by
    intro rb40 hsp4 hx29_4 hx1_4 hx2_4 hx19_4 hx20_4 _
    let w20Full := rb40.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20_4
    have hrb : rb40 = { rb40 with
        sp := spF, x29 := spF + 0x30#64, x1 := rb0.x1, x2 := rb0.x2, x19 := rb0.x0, x20 := w20Full } := by
      cases rb40; dsimp only [spF, w20Full] at *; simp only [hsp4, hx29_4, hx1_4, hx2_4, hx19_4]
    conv in regsOwn rb40 => rw [hrb]
    sym_open_inv [ChainOwn] as ⟨padSelf, _, _⟩
    rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
    rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
    obtain ⟨Body, hBody_eq, hvd_eq, _⟩ := unpack_vecDequeAt m.Block rb0.x1 bufPtr cap head ch.links
    rw [hvd_eq]; sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hgt_cur : ¬ (rb0.x2 > ch.currentEpoch) := fun hg => by unfold Chain.epochIdx at hepoch_ok; simp [hg] at hepoch_ok
    have hle_cur : rb0.x2 ≤ ch.currentEpoch := by
      rw [BitVec.le_def]; rw [GT.gt, BitVec.lt_def] at hgt_cur; omega
    have hblo48 : decide (ch.currentEpoch < rb0.x2) = false := decide_eq_false hgt_cur
    let back := (ch.currentEpoch - rb0.x2).toNat
    have hback : back < ch.links.length ∧ epochIndex = ch.links.length - 1 - back := by
      unfold Chain.epochIdx at hepoch_ok; dsimp only [GT.gt, GE.ge] at hepoch_ok
      simp only [hgt_cur, ↓reduceIte] at hepoch_ok
      split at hepoch_ok <;> [cases hepoch_ok; (cases hepoch_ok; exact ⟨by dsimp only [back]; omega, rfl⟩)]
    rcases hback with ⟨hback_lt, hepochIdx_def⟩
    have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - rb0.x2) = false := by
      rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hidx_lt : epochIndex < ch.links.length := by omega
    have hhd_lt : head < cap := hhd_pos (by omega)
    have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
    have hblo60 : decide ((BitVec.ofNat 64 ch.links.length).toNat +
        (~~~(ch.currentEpoch - rb0.x2)).toNat < 18446744073709551616) = false := by
      rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]
      have : (ch.currentEpoch - rb0.x2).toNat = back := rfl; rw [this]; omega
    rw [hBody_eq]; dsimp only [VecDequeBody]
    obtain ⟨_, Rfocus, hex_focus, _⟩ := vecDequeAt_focus_nth m.Block rb0.x1 bufPtr cap head epochIndex
      ch.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
    sep_rw [hex_focus]
    let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
    let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
    have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
    dsimp only [ChainEpochOwn]
    conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
    rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
      show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
      show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
    conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨padR, capP, prevPtr, _, _, _, _, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
    rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
      show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]
    simp only [↓reduceIte]
    refine reaches_join_ptsTo (rb0.x1 + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
      (by rw [show rb0.x1 + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = rb0.x1 + 0x10#64
              from addr_add_nat_add rb0.x1 8 8]; sep_frame; exact Entails.rfl) ?_
    obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
    sym_steps to 0x64
    conv in regsOwn _ => rw [mvn_add_epochIdx hle_cur hback_lt (by omega), ← hepochIdx_def]
    sym_steps to 0x88
    refine reaches_split_ptsTo (rb0.x1 + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x1 + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = rb0.x1 + 0x10#64 from
      addr_add_nat_add rb0.x1 8 8]
    have hx22_link : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
        (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) =
            true then 0#64 else BitVec.ofNat 64 cap)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = linkPtr := by
      change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
      rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
            intro b x y; cases b <;> rfl]; exact hcsel_madd
    conv in regsOwn _ => rw [hx22_link]
    sym_steps to 0x9c
    conv in regsOwn _ => rw [x9_cmp_norm targetLink.recv.ctr idx w20Full hw20_tr]
    obtain ⟨_, _, hcmp_gt⟩ := ord_cmp_u32_flags idx targetLink.recv.ctr
    rcases hcases with ⟨hlt_ctr, hovf_r1⟩ | ⟨hgt_ctr, hjump_le, hr23⟩
    · have hle_f : decide (targetLink.recv.ctr ≤ idx) = false := by
        rw [decide_eq_false_iff_not, BitVec.le_def]; rw [BitVec.lt_def] at hlt_ctr; omega
      conv in regsOwn _ => rw [show ((if decide (targetLink.recv.ctr ≤ idx) = true then
          if decide (targetLink.recv.ctr < idx) = true then 1#32 else 0#32 else ~~~0#32) &&& 0xff#32) = 0xff#32 by
        rw [hle_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl]
      sym_steps to 0x114
      refine reaches_split_uninit spF 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_split_uninit (spF + 8#64) 8 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + 8#64 + BitVec.ofNat 64 8 = spF + 0x10#64 from addr_add_nat_add spF 8 8]
      sym_steps to 0x138
      conv in regsOwn _ => rw [bv_umulh_div36_mul36_eq (by omega),
        show (targetLink.recv.prev.data.length / 36) * 36 = targetLink.recv.prev.data.length by omega]
      have hbne_140 : (BitVec.ofNat 64 targetLink.recv.prev.data.length -
          BitVec.ofNat 64 targetLink.recv.prev.data.length != 0#64) = false := by rw [BitVec.sub_self]; rfl
      sym_steps to 0x154
      conv in regsOwn _ =>
        simp (config := { failIfUnchanged := false }) only [hw20_tr, tr32_ze64]
        rw [csel64_maxOoo_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      have hbhs_ovf : decide (4294967296 ≤ ch.params.maxOooKeysOrDefault.toNat + idx.toNat) = true := by
        rw [decide_eq_true_iff, hparams, dparams_maxOoo]; change 4294967296 ≤ 2000 + idx.toNat; omega
      sym_steps to 0x4d8
      sym_call (panicConstAddAt_of_loc' hloc155 hsb_pan hp)
      exact reaches_false_of_call
    · conv in regsOwn _ => rw [hcmp_gt hgt_ctr]
      sym_steps to 0xac
      have hctr_lt_idx : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt_ctr
      have hlt_false : ¬ (idx < targetLink.recv.ctr) := by rw [BitVec.lt_def]; omega
      have heq_false : (idx == targetLink.recv.ctr) = false :=
        beq_false_of_ne (fun h => BitVec.lt_irrefl _ (h ▸ hgt_ctr))
      have hblo_ac : decide (w20Full.truncate 32 < targetLink.recv.ctr) = false := by
        rw [hw20_tr, decide_eq_false_iff_not]; exact hlt_false
      sym_steps to 0xc4
      conv in regsOwn _ =>
        simp (config := { failIfUnchanged := false }) only [hw20_tr, tr32_ze64]
        rw [csel64_maxJump_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      have hbls_jump : decide (idx - targetLink.recv.ctr ≤ ch.params.maxJumpOrDefault) = true := by
        rw [hparams, dparams_maxJump]; exact decide_eq_true hjump_le
      conv in SpqrByteVecOwn _ (linkPtr + 0x38#64) _ _ => unfold SpqrByteVecOwn
      sym_open_inv as ⟨capN, nextPtr, _, hcN_le, _, _, hnext_cap_bnd⟩
      rw [spqrByteVec_body_eq m.Block hcN_le, hnext_len,
        show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 56 8,
        show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 56 16,
        show BitVec.ofNat 64 32 = 32#64 from rfl]
      refine reaches_join_ptsTo (linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64) (by simp)
        (by rw [show linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length = linkPtr + 0x48#64
                from addr_add_nat_add linkPtr 64 8]; sep_frame; exact Entails.rfl) ?_
      refine reaches_split_uninit spF 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_split_uninit (spF + 8#64) 36 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + 8#64 + BitVec.ofNat 64 36 = spF + 44#64 from addr_add_nat_add spF 8 36]
      sym_steps to 0x174
      conv in regsOwn _ =>
        rw [csel64_maxOoo_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      rcases hr23 with hovf_r2 | ⟨hovf2_lt, hovf_r3⟩
      · have hbhs_ovf2 : decide (4294967296 ≤ targetLink.recv.ctr.toNat + ch.params.maxOooKeysOrDefault.toNat) = true := by
          rw [decide_eq_true_iff, hparams, dparams_maxOoo]; change 4294967296 ≤ targetLink.recv.ctr.toNat + 2000; omega
        sym_steps to 0x4f0; sym_call (panicConstAddAt_of_loc' hloc164 hsb_pan hp); exact reaches_false_of_call
      · have hbhs_ovf2 : decide (4294967296 ≤ targetLink.recv.ctr.toNat + ch.params.maxOooKeysOrDefault.toNat) = false := by
          rw [decide_eq_false_iff_not, hparams, dparams_maxOoo]
          change ¬ (4294967296 ≤ targetLink.recv.ctr.toNat + 2000); omega
        have hcmn_ctr : (targetLink.recv.ctr + BitVec.truncate 32 1#64 == 0#32) = false :=
          add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx) hctr_lt_idx)
        have hjump_f : (idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault) = False := by
          rw [hparams, dparams_maxJump]; dsimp only [GT.gt]
          exact propext ⟨fun h => by rw [BitVec.lt_def] at h; rw [BitVec.le_def] at hjump_le; omega, False.elim⟩
        let maxBase := targetLink.recv.prev.data.length + 36 * (idx.toNat - targetLink.recv.ctr.toNat)
        let maxCap := recvMaxCap targetLink idx
        have hsub_le25k : idx.toNat - targetLink.recv.ctr.toNat ≤ 25000 := by
          rwa [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt_ctr)] at hjump_le
        have hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ := by
          dsimp only [maxCap, recvMaxCap, MAX_MALLOC_REQ]; rw [Nat.max_le]; omega
        have hcostP : chainRecvKeyPhysCost ch rb0.x2 idx =
            (idx.toNat - targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32 := by
          simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump_f, maxCap]
        have hcostS : chainRecvKeySlotsCost ch rb0.x2 idx =
            (idx.toNat - targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32 := by
          simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump_f]
        let steps := (2 ^ 32 - 2001) - targetLink.recv.ctr.toNat
        have hsteps_le : steps ≤ idx.toNat - targetLink.recv.ctr.toNat := by omega
        have hstepsP : steps * recvStepPhys maxCap + mallocPhysCost 35 ≤ pa := by
          have := Nat.mul_le_mul_right (recvStepPhys maxCap) hsteps_le; omega
        have hstepsS : steps * recvStepSlots + mallocSlotsCost 35 ≤ sa := by
          have := Nat.mul_le_mul_right recvStepSlots hsteps_le; omega
        have hx23_2000 : BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault = 2000#64 := by rw [hparams, dparams_maxOoo]; rfl
        have hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64 := by rw [hnext_len] at hcN_le; omega
        let hadv_of {post : BitVec 64 → SepProp} := recv_key_advance_panic_loop (post := post) F m hpl hpl_spqr hctx hcode hro_cst32 hro
          hconcat hhkdf hshim halloc hrealloc hdealloc hp
          spF rb0.x0 linkPtr nextPtr idx maxBase maxCap (sn - 128) rb0
          hspF_al hspF_bnd48 hsb_pan (by omega) (by omega) (by omega) hlink_bnd hnext_bnd rfl hmaxCap_le hovf_r3 steps
        have hctr_ooo_nat : (targetLink.recv.ctr + ch.params.maxOooKeysOrDefault).toNat =
            targetLink.recv.ctr.toNat + 2000 := by
          rw [hparams, dparams_maxOoo, BitVec.toNat_add]
          change (targetLink.recv.ctr.toNat + 2000) % 4294967296 = _
          exact Nat.mod_eq_of_lt hovf2_lt
        by_cases hclear : idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault
        · have hbls_clr : decide (w20Full.truncate 32 ≤ targetLink.recv.ctr + ch.params.maxOooKeysOrDefault) = false := by
            dsimp only [GT.gt] at hclear; rw [hw20_tr, decide_eq_false_iff_not, BitVec.le_def, hctr_ooo_nat]
            rw [BitVec.lt_def, hctr_ooo_nat] at hclear; omega
          sym_steps to 0x1c0; sym_bind_regs rb1c0
          by_cases hcP0 : capP = 0
          · simp only [hcP0, ite_true]
            exact Reaches.mono_pre (by dsimp only; simp only [ite_true]; sep_frame; exact Entails.rfl)
              (hadv_of 0 prevPtr ⟨targetLink.recv.ctr, targetLink.recv.next, ⟨[]⟩⟩ pa sa _ rb1c0
                (by dsimp only; omega) hnext_len (by dsimp only [maxBase, List.length_nil]; omega)
                (Nat.zero_le _) (by decide)
                hprev_ne (by omega) hstepsP hstepsS rfl rfl (by dsimp only [rb1c0]; simp) rfl hw20_tr
                rfl rfl (by dsimp only [rb1c0]; exact hx23_2000) rfl (by by_recv_cs))
          · simp only [hcP0, ite_false]
            refine reaches_forget_ptsTo prevPtr targetLink.recv.prev.data.length
              (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_merge_uninit prevPtr targetLink.recv.prev.data.length
              (capP - targetLink.recv.prev.data.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
            rw [Nat.add_sub_of_le hprev_le,
              show ptsToUninit prevPtr capP =
                (ptsTo prevPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit (prevPtr + 0#64) (capP - 0)) by
                rw [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, Carbon.emp_sepConj]]
            exact Reaches.mono_pre (by dsimp only; simp only [hcP0, ite_false]; sep_frame; exact Entails.rfl)
              (hadv_of capP prevPtr ⟨targetLink.recv.ctr, targetLink.recv.next, ⟨[]⟩⟩ pa sa _ rb1c0
                (by dsimp only; omega) hnext_len (by dsimp only [maxBase, List.length_nil]; omega)
                (Nat.zero_le _) hcapP_lt63
                hprev_ne hprev_bnd hstepsP hstepsS rfl rfl (by dsimp only [rb1c0]; simp) rfl hw20_tr
                rfl rfl (by dsimp only [rb1c0]; exact hx23_2000) rfl (by by_recv_cs))
        · have hbls_clr : decide (w20Full.truncate 32 ≤ targetLink.recv.ctr + ch.params.maxOooKeysOrDefault) = true := by
            dsimp only [GT.gt] at hclear; rw [hw20_tr, decide_eq_true_iff, BitVec.le_def, hctr_ooo_nat]
            rw [BitVec.lt_def, hctr_ooo_nat] at hclear; omega
          sym_steps to 0x1c0; sym_bind_regs rb1c0
          exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
            (hadv_of capP prevPtr targetLink.recv pa sa _ rb1c0
              (by omega) hnext_len (by dsimp only [maxBase]; omega) hprev_le hcapP_lt63
              hprev_ne hprev_bnd hstepsP hstepsS rfl rfl (by dsimp only [rb1c0]; simp) rfl hw20_tr
              rfl rfl (by dsimp only [rb1c0]; exact hx23_2000) rfl (by by_recv_cs))
  by_cases hex2_0 : rb0.x2 = 0#64
  · have hcbnz_w20 : (idx != 0#32) = true := bne_iff_ne.mpr (fun hz => by rw [hex2_0, hz] at hne0; cases hne0)
    conv in regsOwn _ => rw [hex2_0]
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm)
      (hat40 rb40 rfl rfl rfl hex2_0.symm rfl (by dsimp only [rb40]; simp) (CalleeSavedPreserved.refl rb0))
  · have hcbnz_x2 : (rb0.x2 != 0#64) = true := bne_iff_ne.mpr hex2_0
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm)
      (hat40 rb40 rfl rfl rfl rfl rfl (by dsimp only [rb40]; simp) (CalleeSavedPreserved.refl rb0))

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecv
