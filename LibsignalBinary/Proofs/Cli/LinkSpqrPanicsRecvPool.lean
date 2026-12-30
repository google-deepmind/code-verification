/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Spqr.PoolAlloc1
import LibsignalBinary.Proofs.Spqr.PoolAlloc2a
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Pooled `Chain::recv_key` Panic Classification & Contracts (`Cli.LinkSpqrPanicsRecvPool`)

Proves `recvKey_panic_cases_of_chainOk` and the pooled `12.0 MB` / `1,620`-slot location-aware
`AbiCallOk` divergence contracts for `chainRecvKeyAtom` (`Chain::recv_key`) under `ChainOk` and
`RecvSmallTight`: `chain_recv_key_panic_shared_ok` and `chain_recv_key_panic_sharedOnce_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk GName SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64
  ptsToUninit pure_sepConj_elim_left sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rawVecGrowCapGen)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Direction ChainError ChainResult ChainParamsPB
  KeyHistory ChainEpochDirection Chain chainNextInfo spqrHkdfWith)
open CryptoVerification.SpqrV1Sync.ChainSync (dparams histEntry keyAt seedAt ChainOk HistRepr
  recvDir_key)
open LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase (length_nextAt length_seedAt length_keyAt
  dparams_maxOoo dparams_maxJump)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight crcv_epochIdx_eq)
open LibsignalBinary.Proofs.Runtime.Defs (panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainOwn
  extMemcpySym)
open LibsignalBinary.Proofs.Spqr.ChainDefs (nextKeyInternalAtom chainRecvKeyAtom sliceConcatAtom
  hkdfToSliceAtom cst32Off0Atom SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add length_toBEBytes)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (vecDequeWithCap_eq_exists_at vecDequeAt_focus_nth
  mvn_add_epochIdx)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (ctr_ne_max_of_lt growCap_u8_le_maxCap)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (bv_umulh_div36_mul36_eq tr32_ze64
  csel64_maxJump_eq csel64_maxOoo_eq VecDequeBody unpack_vecDequeAt)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (spqrDoReservePoolFreshSpec spqrDoReservePoolGrowSpec
  spqr_do_reserve_pool_fresh_atom_ok spqr_do_reserve_pool_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SpqrPoolEnv sharedPool_to_deserHeap0)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (prevPotPhys prevPotSlots6400 prevPotPhys_le
  prevPotSlots6400_le prevPot_grow_step nextKeyInternalPoolSpec next_key_internal_pool_atom_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeyPoolSN chainRecvKeySmallB chainRecvKeyPoolPhys chainRecvKeyPoolSlots
  epochIdx_ok_bounds)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (abiCallOk_frame_conseq mSharedSha mSharedSha_heap
  mSharedOnce mSharedOnce_heap)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx
  cliSpqrPanic_loc_contexts panicConstAddAt_of_loc')

/-! ## 1. Pure Panic Classification & Pooled `AbiSpec` -/

private theorem histRepr_mod36 {F : ShaCompress} {seed : List (BitVec 8)} {S : Finset Nat}
    {h : KeyHistory} (hrepr : HistRepr F seed S h) : h.data.length % 36 = 0 := by
  rcases hrepr with ⟨L, _, _, hdata⟩
  have hent : ∀ j, (histEntry j (keyAt F seed (j - 1))).length = 36 := fun j => by
    unfold histEntry; rw [List.length_append, length_toBEBytes, length_keyAt]
  have hlen : ∀ xs : List Nat,
      (xs.map fun j => histEntry j (keyAt F seed (j - 1))).flatten.length = 36 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons j ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [hent j, ih]; omega
  rw [hdata, hlen L]; omega

private theorem getLoop_isPanic_false (self : KeyHistory) (atIdx : BitVec 32)
    (want : List (BitVec 8)) (params : ChainParamsPB) :
    ∀ (n i : Nat), self.data.length - i ≤ n →
      (KeyHistory.getLoop self atIdx want params i).isPanic = false
  | 0, i, h => by
    rw [KeyHistory.getLoop]
    simp [show ¬ (i < self.data.length) by omega, ChainResult.isPanic, ChainError.isPanic]
  | n + 1, i, h => by
    rw [KeyHistory.getLoop]
    by_cases hi : i < self.data.length
    · simp only [hi, ↓reduceDIte]
      split
      · rfl
      · exact getLoop_isPanic_false self atIdx want params n (i + KeyHistory.KEY_SIZE)
          (by simp [KeyHistory.KEY_SIZE]; omega)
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
    · simp [heidx, ChainResult.ofError, Bind.bind, Except.bind, ChainResult.isPanic,
        ChainError.isPanic] at hp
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
      have hp0 := hp; unfold ChainEpochDirection.key at hp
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
            | ok _ => simp [hgl, Bind.bind, Except.bind, Pure.pure, Except.pure,
                ChainResult.isPanic] at hp
            | error e =>
              have hgp := getLoop_isPanic_false targetLink.recv.prev idx (toBEBytes 4 idx) dparams
                targetLink.recv.prev.data.length 0 (Nat.le_refl _)
              simp only [hgl, ChainResult.isPanic] at hgp
              simp only [hgl, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                ChainResult.isPanic] at hp
              exact absurd hp (by rw [hgp]; decide)
      · simp only [hlt, ↓reduceIte] at hp
        by_cases heq : (idx == targetLink.recv.ctr) = true
        · simp [heq, ChainResult.isPanic, ChainError.isPanic] at hp
        · have hgt : targetLink.recv.ctr < idx := by
            have hne : idx.toNat ≠ targetLink.recv.ctr.toNat :=
              fun h => heq (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
            rw [BitVec.lt_def] at hlt ⊢; omega
          simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte,
            dparams_maxJump] at hp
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
                have h := hjump_bv
                rwa [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt)] at h
              have hnew : idx.toNat ∉ recvSet epoch.toNat := fun hm => by
                have hsup := Finset.le_sup (f := id) hm
                dsimp only [id] at hsup; rw [← hrok.hctr] at hsup; omega
              obtain ⟨_, hkey_ok, _⟩ := recvDir_key F seed hseed (recvSet epoch.toNat)
                targetLink.recv hrok idx.toNat (by omega) hnew
                (fun _ => by rw [← hrok.hctr]; exact hjump_nat)
                (fun hlt' => by rw [← hrok.hctr] at hlt'; omega) (by omega)
                (by rw [← hrok.hctr]; omega)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hkey_ok
              simp [hkey_ok, Pure.pure, Except.pure, ChainResult.isPanic] at hp0

/-- Stack requirement for `chainRecvKeyAtom` on reachable panics. -/
@[expose] def chainRecvKeyPanicPoolSN (hs : Nat) : Nat :=
  Nat.max (128 + PANIC_HOOK_STACK) (chainRecvKeyPoolSN hs)

/-- Parameterized-budget AAPCS64 panic contract for `chainRecvKeyAtom` (`Chain::recv_key`). -/
@[expose] def chainRecvKeyPanicPoolSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa pn sln sn : Nat) :
    AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3.truncate 32 = idx ∧
      sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧
      pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainRecvKeyPanicPoolSpec

/-- Under `ChainOk` and `RecvSmallTight`, `chainRecvKeyPool{Phys,Slots}` evaluate to their
pooled constants (`12,000,000` B and `1,620` slots). -/
theorem chainRecvKeySmallB_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (epoch : Epoch) (idx : BitVec 32) :
    chainRecvKeySmallB ch = true ∧
      chainRecvKeyPoolPhys ch epoch idx = CHAIN_RECV_KEY_POOL_PHYS ∧
      chainRecvKeyPoolSlots ch epoch idx = CHAIN_RECV_KEY_POOL_SLOTS := by
  have hsb : chainRecvKeySmallB ch = true := by
    unfold chainRecvKeySmallB
    rw [decide_eq_true_iff, hok.hparams, dparams_maxJump, dparams_maxOoo]
    exact ⟨by decide, by decide, hsmall⟩
  exact ⟨hsb, by simp [chainRecvKeyPoolPhys, hsb], by simp [chainRecvKeyPoolSlots, hsb]⟩

/-! ## 2. ProofLib V5 Certification & Pooled `keyAdvanceLoop` Panic Induction -/

private def recvKeyPanicLiveOff (off : Nat) : Bool :=
  off < 660 || off == 1208 || off == 1232 || off == 1256

private def recvKeyPanicHints : ProofLib.Arm64.V4.Arm64AtomHints :=
  let h := GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp.cliSpqrChainRecvKey_hints
  { h with blocks := h.blocks.map fun b => if recvKeyPanicLiveOff b.off then b else { b with dead := true } }

private def recvKeyPanicL1 : ProofLib.V4.V4Fn :=
  let f := GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp.cliSpqrChainRecvKey_l1
  let bs := GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp.cliSpqrChainRecvKey_hints.blocks
  { f with blocks := f.blocks.mapIdx fun i b =>
      if (bs[i]?.map (fun bh => recvKeyPanicLiveOff bh.off)).getD false then b
      else { b with ops := [], term := .unreachable } }

private theorem recvKeyPanic_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom chainRecvKeyAtom
      GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp.cliSpqrChainRecvKey_ccTable
      recvKeyPanicHints recvKeyPanicL1 = true := by
  decide +kernel

private theorem recvKeyPanic_no_tls :
    ProofLib.Arm64.V4.fnUsesTlsBase recvKeyPanicL1 = false := by
  decide +kernel

private theorem recvKeyPanic_live_relocs :
    ∀ r ∈ chainRecvKeyAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (∃ b ∈ recvKeyPanicHints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
      r.offset = 0x1d8 ∨ r.offset = 0x23c ∨ r.offset = 0x258 ∨
      r.offset = 0x4c0 ∨ r.offset = 0x4d8 ∨ r.offset = 0x4f0 := by
  have hall : (chainRecvKeyAtom.relocs.all fun r =>
      !(decide (r.kind = .call26 ∨ r.kind = .jump26)) ||
      !(recvKeyPanicHints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) ||
      r.offset == 0x1d8 || r.offset == 0x23c || r.offset == 0x258 ||
      r.offset == 0x4c0 || r.offset == 0x4d8 || r.offset == 0x4f0) = true := by decide +kernel
  intro r hr hkind hlive
  have h1 := List.all_eq_true.mp hall r hr
  have hliveB : (recvKeyPanicHints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true := by
    obtain ⟨b, hb, hnd, hlo, hhi⟩ := hlive
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rw [hliveB] at h1; simp [hkind] at h1; tauto

private def recvKeyPanicSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr nextKeyInternalAtom.id
  | 1 => pl.atomAddr spqrDoReserveAtom.id
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 4 => pl.atomAddr Generated.Spqr.cst16_off100AtomId
  | 5 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_153AtomId
  | 6 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"
  | 7 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_157AtomId
  | 8 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_168AtomId
  | 9 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_169AtomId
  | 10 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6option13expect_failed"
  | 11 => pl.atomAddr Generated.Spqr.cst8_off50AtomId
  | 12 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_158AtomId
  | 13 => pl.symAddr "_RINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4_"
  | 14 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_156AtomId
  | 15 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_151AtomId
  | 16 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_152AtomId
  | 17 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking5panic"
  | 18 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_165AtomId
  | 19 => pl.symAddr panicConstAddSym
  | 20 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166AtomId
  | 21 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_163AtomId
  | 22 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflow"
  | 23 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155AtomId
  | 24 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 25 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164AtomId
  | 26 => pl.atomAddr chainRecvKeyAtom.id
  | _ => 0#64

private theorem recvKeyPanic_stk_le {hs sn : Nat} (h : chainRecvKeyPanicPoolSN hs ≤ sn) :
    128 + Nat.max PANIC_HOOK_STACK (Nat.max (176 + (96 + 4880) + hs + 1680) (112 + 4960)) ≤ sn := by
  dsimp only [chainRecvKeyPanicPoolSN, chainRecvKeyPoolSN] at h
  have h1 : 128 + PANIC_HOOK_STACK ≤ sn := Nat.le_trans (Nat.le_max_left _ _) h
  have h2 : 304 + 4976 + hs + 4880 + 4960 + 1680 ≤ sn := Nat.le_trans (Nat.le_max_right _ _) h
  have h3 : 128 + (176 + (96 + 4880) + hs + 1680) ≤ sn :=
    Nat.le_trans (by clear h h1 h2; omega) h2
  have h4 : 128 + (112 + 4960) ≤ sn :=
    Nat.le_trans (by clear h h1 h2 h3; omega) h3
  change 128 + max PANIC_HOOK_STACK (max (176 + (96 + 4880) + hs + 1680) (112 + 4960)) ≤ sn
  rw [← Nat.add_max_add_left, ← Nat.add_max_add_left]
  exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h3, h4⟩⟩

private theorem mulhU_div36_mul36 {n : Nat} (hn : n < 2 ^ 63) (hm : n % 36 = 0) :
    ((ProofLib.V4.evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64
        (BitVec.ofNat 64 n) 16397105843297379215#64 >>> 5 +
      ProofLib.V4.evalBinOp ProofLib.V4.BinOp.mulhU ProofLib.V4.W.w64
        (BitVec.ofNat 64 n) 16397105843297379215#64 >>> 5 <<< 3) <<< 2) =
    BitVec.ofNat 64 n := by
  have h1 := LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure.bv_div36_mul36_eq hn
  rw [show n / 36 * 36 = n by omega] at h1
  exact h1

private theorem recvKeyPanic_blk24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paF saF remP remS : Nat}
    {x0 linkPtr : BitVec 64} {idx ctr' : BitVec 32} {outKey : List (BitVec 8)}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {prevLen : Nat} {frame : SepProp}
    (houtKey_len : outKey.length = 32)
    (hctr'_ne : ctr' + 1#32 ≠ 0#32)
    (hlen_36 : prevLen + 36 ≤ 151236)
    (hCont : ∀ (cap2 : Nat) (prevPtr2 : BitVec 64) (prevBs2 : List (BitVec 8)),
      prevBs2.length = prevLen + 36 →
      prevBs2.length ≤ cap2 → cap2 < 2 ^ 63 →
      prevPtr2 ≠ 0#64 → prevPtr2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
        ptsToU32 (linkPtr + 104#64) .full ctr' ∗
        ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 88#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs2.length) ∗
        ptsTo prevPtr2 .full prevBs2 ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 prevBs2.length) (cap2 - prevBs2.length) ∗
        MallocngBlock γ prevPtr2 cap2 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 cap2) (remS + prevPotSlots6400 cap2) ∗
        frame) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
          prog ext { tlsBase := 0#64 } fun o _ => onExit o)
        ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
        (fun o _ => onExit o) 26
        [ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 ctr'),
         ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
         ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)])
    (v0 : ProofLib.V4.Val) (cap2 : Nat) (prevPtr2 : BitVec 64) (prevBs1 : List (BitVec 8))
    (hlen1 : prevBs1.length = prevLen + 4)
    (hcap2_ge36 : prevLen + 36 ≤ cap2) (hcap2_lt63 : cap2 < 2 ^ 63)
    (hp2_ne : prevPtr2 ≠ 0#64) (hp2_bnd : prevPtr2.toNat + cap2 ≤ 2 ^ 64) :
    (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
      ptsToU32 (linkPtr + 104#64) .full ctr' ∗
      ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 cap2) ∗
      ptsToU64 (linkPtr + 88#64) .full prevPtr2 ∗
      ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 (prevLen + 4)) ∗
      ptsTo prevPtr2 .full prevBs1 ∗
      ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) (cap2 - (prevLen + 4)) ∗
      MallocngBlock γ prevPtr2 cap2 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF
        (remP + prevPotPhys 302472 cap2) (remS + prevPotSlots6400 cap2) ∗
      frame) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
        prog ext { tlsBase := 0#64 } fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
      (fun o _ => onExit o) 24
      [v0, ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
       ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 (prevLen + 4)),
       ProofLib.V4.Val.int .w64 prevPtr2, ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
       ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)] := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  have hsp32 : ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) (cap2 - (prevLen + 4)) =
      ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) 16 ∗
      ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64) 16 ∗
      ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevLen + 36)) (cap2 - (prevLen + 36)) := by
    conv => lhs; rw [show cap2 - (prevLen + 4) = 16 + (16 + (cap2 - (prevLen + 36))) by omega]
    rw [AtomSep.ptsToUninit_split (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) 16
      (16 + (cap2 - (prevLen + 36))) (by omega),
      AtomSep.ptsToUninit_split (prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64) 16
        (cap2 - (prevLen + 36)) (by omega)]
    rw [show prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64 + 16#64 =
      prevPtr2 + BitVec.ofNat 64 (prevLen + 36) from by
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (16#64 + 16#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]]
  have hout_sp : ptsTo (ab 0 + 12#64) .full outKey =
      AtomSep.ptsToU128 (ab 0 + 12#64) .full (word128OfBytesLE (outKey.take 16) 0) ∗
      AtomSep.ptsToU128 (ab 0 + 28#64) .full (word128OfBytesLE (outKey.drop 16) 0) := by
    have h1 : ptsTo (ab 0 + 12#64) .full (outKey.take 16 ++ outKey.drop 16) =
        ptsTo (ab 0 + 12#64) .full (outKey.take 16) ∗
        ptsTo (ab 0 + 12#64 + BitVec.ofNat 64 (outKey.take 16).length) .full (outKey.drop 16) :=
      AtomSep.ptsTo_append (by simp [houtKey_len])
    rw [List.take_append_drop, show (outKey.take 16).length = 16 by simp [houtKey_len],
      show ab 0 + 12#64 + BitVec.ofNat 64 16 = ab 0 + 28#64 from addr_add_nat_add (ab 0) 12 16] at h1
    rw [h1]; unfold AtomSep.ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [houtKey_len]),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [houtKey_len])]
    simp [List.take_take, List.take_of_length_le (by simp [houtKey_len] : (outKey.drop 16).length ≤ 16)]
  conv => lhs; rw [hsp32, hout_sp]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  rw [show (ctr' + 1#32 == 0#32) = false from beq_eq_false_iff_ne.mpr hctr'_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let bs16a := Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE (outKey.take 16) 0))
  let bs16b := Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE (outKey.drop 16) 0))
  have hbs16a_len : bs16a.length = 16 := by simp [bs16a, Val.encodeLE]
  have hbs16b_len : bs16b.length = 16 := by simp [bs16b, Val.encodeLE]
  let prevBs2 := prevBs1 ++ bs16a ++ bs16b
  have hlen2 : prevBs2.length = prevLen + 36 := by
    simp [prevBs2, hlen1, hbs16a_len, hbs16b_len]
  have hjoin2 : ptsTo prevPtr2 .full prevBs1 ∗
        ptsTo (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) .full bs16a ∗
        ptsTo (prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64) .full bs16b =
      ptsTo prevPtr2 .full prevBs2 := by
    have ha := (AtomSep.ptsTo_append (addr := prevPtr2) (dq := .full) (bs1 := prevBs1) (bs2 := bs16a)
      (by omega)).symm
    rw [hlen1] at ha
    have hb := (AtomSep.ptsTo_append (addr := prevPtr2) (dq := .full) (bs1 := prevBs1 ++ bs16a) (bs2 := bs16b)
      (by simp [hlen1, hbs16a_len, hbs16b_len]; omega)).symm
    rw [show (prevBs1 ++ bs16a).length = prevLen + 4 + 16 by simp [hlen1, hbs16a_len],
      show prevPtr2 + BitVec.ofNat 64 (prevLen + 4 + 16) =
        prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64 from by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]] at hb
    rw [← AtomSep.sepConj_assoc, ha]; exact hb
  have hlen2_u64 : ptsTo (linkPtr + 96#64) .full
        (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 (prevLen + 4) + 32#64))) =
      ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs2.length) := by
    rw [hlen2, show BitVec.ofNat 64 (prevLen + 4) + 32#64 = BitVec.ofNat 64 (prevLen + 36) from by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]]
    rfl
  have hc := hCont cap2 prevPtr2 prevBs2 hlen2 (by omega) hcap2_lt63 hp2_ne hp2_bnd
  conv => lhs; rw [hlen2_u64]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo prevPtr2 .full prevBs1 ∗
      ptsTo (prevPtr2 + BitVec.ofNat 64 (prevLen + 4)) .full bs16a ∗
      ptsTo (prevPtr2 + BitVec.ofNat 64 (prevLen + 4) + 16#64) .full bs16b) ∗
    (AtomSep.ptsToU128 (ab 0 + 12#64) .full (word128OfBytesLE (outKey.take 16) 0) ∗
      AtomSep.ptsToU128 (ab 0 + 28#64) .full (word128OfBytesLE (outKey.drop 16) 0)) ∗ _) ?_
  rw [hjoin2, ← hout_sp, ← hlen2]
  exact Entails.trans (by sep_perm) hc

private theorem recvKeyPanic_blk30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paF saF remP remS : Nat}
    {x0 linkPtr : BitVec 64} {idx ctr' : BitVec 32} {outKey : List (BitVec 8)}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {prevBs : List (BitVec 8)} {frame : SepProp}
    (hProg1 : prog.fns 1 = none)
    (hCallResGrow : ∀ (s oldP : BitVec 64) (bs : List (BitVec 8)) (oldCap paF' saF' remP' remS' : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let oldReq := 1 * oldCap
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
                1 ≤ oldCap ∧ oldP ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP' ∧ poolAllocSlots6400 newReq ≤ remS'⌝ ∗
              ptsToU64 s .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (s + 8#64) .full oldP ∗
              ptsTo oldP .full bs ∗
              ptsToUninit (oldP + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              MallocngBlock γ oldP oldReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP' remS'
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF' saF'
                  (remP' - poolAllocPhys newReq) (remS' - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (houtKey_len : outKey.length = 32)
    (hctr'_ne : ctr' + 1#32 ≠ 0#32)
    (hlen_36 : prevBs.length + 36 ≤ 151236)
    (hCont : ∀ (cap2 : Nat) (prevPtr2 : BitVec 64) (prevBs2 : List (BitVec 8)),
      prevBs2.length = prevBs.length + 36 →
      prevBs2.length ≤ cap2 → cap2 < 2 ^ 63 →
      prevPtr2 ≠ 0#64 → prevPtr2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
        ptsToU32 (linkPtr + 104#64) .full ctr' ∗
        ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 88#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs2.length) ∗
        ptsTo prevPtr2 .full prevBs2 ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 prevBs2.length) (cap2 - prevBs2.length) ∗
        MallocngBlock γ prevPtr2 cap2 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 cap2) (remS + prevPotSlots6400 cap2) ∗
        frame) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
          prog ext { tlsBase := 0#64 } fun o _ => onExit o)
        ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
        (fun o _ => onExit o) 26
        [ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 ctr'),
         ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
         ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)])
    (cap1 : Nat) (prevPtr1 : BitVec 64)
    (hcap1_ge4 : prevBs.length + 4 ≤ cap1) (hcap1_lt63 : cap1 < 2 ^ 63)
    (hp1_ne : prevPtr1 ≠ 0#64) (hp1_bnd : prevPtr1.toNat + cap1 ≤ 2 ^ 64) :
    (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
      ptsToU32 (linkPtr + 104#64) .full ctr' ∗
      ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 cap1) ∗
      ptsToU64 (linkPtr + 88#64) .full prevPtr1 ∗
      ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs.length) ∗
      ptsTo prevPtr1 .full prevBs ∗
      ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
      MallocngBlock γ prevPtr1 cap1 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF
        (remP + prevPotPhys 302472 cap1) (remS + prevPotSlots6400 cap1) ∗
      frame) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
        prog ext { tlsBase := 0#64 } fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
      (fun o _ => onExit o) 30
      [ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 prevBs.length), ProofLib.V4.Val.int .w64 x0,
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
       ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
       ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 cap1),
       ProofLib.V4.Val.int .w64 (ab 0 + 8#64),
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 ctr')] := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  have hsp4 : ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) =
      ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) 4 ∗
      ptsToUninit (prevPtr1 + BitVec.ofNat 64 (prevBs.length + 4)) (cap1 - (prevBs.length + 4)) := by
    conv => lhs; rw [show cap1 - prevBs.length = 4 + (cap1 - (prevBs.length + 4)) by omega]
    rw [AtomSep.ptsToUninit_split (prevPtr1 + BitVec.ofNat 64 prevBs.length) 4
      (cap1 - (prevBs.length + 4)) (by omega)]
    rw [show prevPtr1 + BitVec.ofNat 64 prevBs.length + 4#64 =
      prevPtr1 + BitVec.ofNat 64 (prevBs.length + 4) from by
      rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]
  conv => lhs; rw [hsp4]
  prog_enter; prog_steps_block
  let bs4 := Val.encodeLE MemW.w32 (Val.int W.w32 (bvBswap W.w32 ctr'))
  have hbs4_len : bs4.length = 4 := by rfl
  let prevBs1 := prevBs ++ bs4
  have hlen1 : prevBs1.length = prevBs.length + 4 := by simp [prevBs1, hbs4_len]
  have hjoin1 : ptsTo prevPtr1 .full prevBs ∗ ptsTo (prevPtr1 + BitVec.ofNat 64 prevBs.length) .full bs4 =
      ptsTo prevPtr1 .full prevBs1 :=
    (AtomSep.ptsTo_append (addr := prevPtr1) (dq := .full) (bs1 := prevBs) (bs2 := bs4) (by omega)).symm
  have hlen_u64 : ptsTo (linkPtr + 96#64) .full
        (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 prevBs.length + 4#64))) =
      ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) := by
    rw [show BitVec.ofNat 64 prevBs.length + 4#64 = BitVec.ofNat 64 (prevBs.length + 4) from by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]
    rfl
  have hsub1 : (BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 prevBs.length + 4#64)).toNat =
      cap1 - (prevBs.length + 4) := by
    rw [show BitVec.ofNat 64 prevBs.length + 4#64 = BitVec.ofNat 64 (prevBs.length + 4) from by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add],
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases hcap1_ge36 : prevBs.length + 36 ≤ cap1
  · rw [show ((31#64).ule (BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 prevBs.length + 4#64)) &&
        !BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 prevBs.length + 4#64) - 31#64 == 0#64) = true by
      rw [Bool.and_eq_true, BitVec.ule_eq_decide, decide_eq_true_iff, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      refine ⟨by rw [hsub1]; change 31 ≤ _; omega, fun h => ?_⟩
      have h1 := congrArg (· + 31#64) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      have h2 := congrArg BitVec.toNat h1; rw [hsub1] at h2; change _ = 31 at h2; omega]
    simp only [↓reduceIte]
    rw [show BitVec.ofNat 64 prevBs.length + 4#64 = BitVec.ofNat 64 (prevBs.length + 4) from by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]
    have h24 := recvKeyPanic_blk24 (prevLen := prevBs.length) houtKey_len
      hctr'_ne hlen_36 hCont (Val.int .w64 (BitVec.ofNat 64 prevBs.length)) cap1 prevPtr1 prevBs1
      hlen1 hcap1_ge36 hcap1_lt63 hp1_ne hp1_bnd
    refine Entails.trans (by
      rw [show ptsTo (linkPtr + 96#64) .full
            (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 (prevBs.length + 4)))) =
          ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) from rfl]
      sep_perm : _ ⊢
      (ptsTo prevPtr1 .full prevBs ∗ ptsTo (prevPtr1 + BitVec.ofNat 64 prevBs.length) .full bs4) ∗ _) ?_
    rw [hjoin1]
    exact Entails.trans (by sep_perm) h24
  · rw [show ((31#64).ule (BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 prevBs.length + 4#64)) &&
        !BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 prevBs.length + 4#64) - 31#64 == 0#64) = false by
      rw [Bool.and_eq_false_iff, BitVec.ule_eq_decide, Bool.not_eq_false', beq_iff_eq]
      by_cases heq31 : cap1 - (prevBs.length + 4) = 31
      · right; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsub1]; change 31 ≤ _; omega), hsub1, heq31]; rfl
      · left; rw [decide_eq_false_iff_not, hsub1]; change ¬ (31 ≤ _); omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by rw [hlen_u64]; sep_perm : _ ⊢
      (ptsTo prevPtr1 .full prevBs ∗ ptsTo (prevPtr1 + BitVec.ofNat 64 prevBs.length) .full bs4) ∗ _) ?_
    rw [hjoin1]
    prog_enter; prog_steps_block
    have hpot := prevPot_grow_step (oldCap := cap1) (reqCap := prevBs.length + 36)
      (maxBase := 151236) (maxCap := 302472) (by omega) hlen_36 (by decide) rfl
    have hnc_le : rawVecGrowCapGen 1 cap1 (prevBs.length + 36) ≤ 302472 :=
      growCap_u8_le_maxCap (maxBase := 151236) (maxCap := 302472) rfl hlen_36 (by omega)
    have hnc_ge : prevBs.length + 36 ≤ rawVecGrowCapGen 1 cap1 (prevBs.length + 36) := by
      unfold rawVecGrowCapGen
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hlen1_bv : (BitVec.ofNat 64 prevBs.length + 4#64).toNat + (32#64 : BitVec 64).toNat =
        prevBs.length + 36 := by
      rw [show BitVec.ofNat 64 prevBs.length + 4#64 = BitVec.ofNat 64 (prevBs.length + 4) from by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add],
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hCall := hCallResGrow (linkPtr + 80#64) prevPtr1 prevBs1 cap1 paF saF
      (remP + prevPotPhys 302472 cap1) (remS + prevPotSlots6400 cap1)
    have hlink80_bnd : (linkPtr + 80#64).toNat + 16 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 80) (n2 := 16) (by omega)
    have hlink80_8 : linkPtr + 80#64 + 8#64 = linkPtr + 88#64 := addr_add_nat_add linkPtr 80 8
    have hcap1_un : ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs1.length) (cap1 - prevBs1.length) =
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs1.length) (1 * cap1 - prevBs1.length) := by
      rw [Nat.one_mul]
    have hcap1_blk : MallocngBlock γ prevPtr1 cap1 = MallocngBlock γ prevPtr1 (1 * cap1) := by
      rw [Nat.one_mul]
    rw [← hlink80_8, ← hlen1]
    conv => lhs; rw [hcap1_un, hcap1_blk]
    prog_ext_call! hCall => _
    · rw [hlen1_bv]
      refine ⟨rfl, hlink80_bnd, rfl, rfl, le_rfl, by decide, le_rfl, by omega, hp1_ne,
        by omega, by omega, by rw [Nat.one_mul]; omega, by rw [Nat.one_mul]; omega⟩
    rw [hlink80_8]; simp only [hlen1_bv]
    set cap2 := rawVecGrowCapGen 1 cap1 (prevBs.length + 36)
    ipm enter as [[exists newPtr2, [hnp2, hcap2m, hptr2m, hprev2m, hun2m, hblk2m, hheap2m]], hrest2]
    ipm exit
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜newPtr2 ≠ 0#64 ∧ newPtr2.toNat % 16 = 0 ∧
        newPtr2.toNat + 1 * cap2 ≤ USER_VA_LIMIT ∧ newPtr2.toNat + 1 * cap2 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hnp2_ne, _, _, hnp2_bnd⟩ => ?_
    have hheap2_le : DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 cap1 - poolAllocPhys (1 * cap2))
          (remS + prevPotSlots6400 cap1 - poolAllocSlots6400 (1 * cap2)) ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 cap2) (remS + prevPotSlots6400 cap2) := by
      rw [Nat.one_mul]
      exact Protocol.PoolAlloc5c1.deserHeap0_mono γ pl (by omega) (by omega)
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paF saF
        (remP + prevPotPhys 302472 cap1 - poolAllocPhys (1 * cap2))
        (remS + prevPotSlots6400 cap1 - poolAllocSlots6400 (1 * cap2)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hheap2_le) ?_
    rw [Nat.one_mul, hlen1]
    refine Entails.trans ?_
      (recvKeyPanic_blk24 (prevLen := prevBs.length) houtKey_len
        hctr'_ne hlen_36 hCont _ cap2 newPtr2 prevBs1 hlen1 hnc_ge (by omega) hnp2_ne
        (by simpa using hnp2_bnd))
    sep_cancel

private theorem recvKeyPanic_push36 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paF saF remP remS : Nat}
    {x0 linkPtr : BitVec 64} {idx ctr' : BitVec 32} {outKey : List (BitVec 8)}
    {prog : ProofLib.Core.V5.MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {postK : List ProofLib.V4.Val → SepProp}
    {capP : Nat} {prevPtr : BitVec 64} {prevBs : List (BitVec 8)}
    {frame : SepProp}
    (hProg1 : prog.fns 1 = none)
    (hCallResFresh : ∀ (s oldP : BitVec 64) (paF' saF' remP' remS' : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP' ∧ poolAllocSlots6400 newReq ≤ remS'⌝ ∗
              ptsToU64 s .full 0#64 ∗ ptsToU64 (s + 8#64) .full oldP ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP' remS'
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF' saF'
                  (remP' - poolAllocPhys newReq) (remS' - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hCallResGrow : ∀ (s oldP : BitVec 64) (bs : List (BitVec 8)) (oldCap paF' saF' remP' remS' : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let oldReq := 1 * oldCap
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
                1 ≤ oldCap ∧ oldP ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP' ∧ poolAllocSlots6400 newReq ≤ remS'⌝ ∗
              ptsToU64 s .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (s + 8#64) .full oldP ∗
              ptsTo oldP .full bs ∗
              ptsToUninit (oldP + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              MallocngBlock γ oldP oldReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP' remS'
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF' saF'
                  (remP' - poolAllocPhys newReq) (remS' - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (houtKey_len : outKey.length = 32)
    (hctr'_ne : ctr' + 1#32 ≠ 0#32)
    (hlen_36 : prevBs.length + 36 ≤ 151236)
    (hcap_le : prevBs.length ≤ capP) (hcap_lt63 : capP < 2 ^ 63)
    (hp_ne : prevPtr ≠ 0#64) (hp_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hCont : ∀ (cap2 : Nat) (prevPtr2 : BitVec 64) (prevBs2 : List (BitVec 8)),
      prevBs2.length = prevBs.length + 36 →
      prevBs2.length ≤ cap2 → cap2 < 2 ^ 63 →
      prevPtr2 ≠ 0#64 → prevPtr2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
        ptsToU32 (linkPtr + 104#64) .full ctr' ∗
        ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 88#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs2.length) ∗
        ptsTo prevPtr2 .full prevBs2 ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 prevBs2.length) (cap2 - prevBs2.length) ∗
        MallocngBlock γ prevPtr2 cap2 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 cap2) (remS + prevPotSlots6400 cap2) ∗
        frame) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
          prog ext { tlsBase := 0#64 } fun o _ => onExit o)
        ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
        (fun o _ => onExit o) 26
        [ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 ctr'),
         ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
         ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)]) :
    (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey ∗
      ptsToU32 (linkPtr + 104#64) .full ctr' ∗
      ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 capP) ∗
      ptsToU64 (linkPtr + 88#64) .full prevPtr ∗
      ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs.length) ∗
      (if capP = 0 then emp else
        ptsTo prevPtr .full prevBs ∗
        ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) ∗
        MallocngBlock γ prevPtr capP) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF
        (remP + prevPotPhys 302472 capP) (remS + prevPotSlots6400 capP) ∗
      frame) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
        prog ext { tlsBase := 0#64 } fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
      (fun o _ => onExit o) 29
      [ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
       ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
       ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)] := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  prog_enter; prog_steps_block
  by_cases hcap_ge4 : prevBs.length + 4 ≤ capP
  · rw [show ((3#64).ule (BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length) &&
        !BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length - 3#64 == 0#64) = true by
      rw [Bool.and_eq_true, BitVec.ule_eq_decide, decide_eq_true_iff, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      have hsub : (BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length).toNat = capP - prevBs.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [hsub]; change 3 ≤ _; omega, fun h => ?_⟩
      have h1 := congrArg (· + 3#64) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      have h2 := congrArg BitVec.toNat h1; rw [hsub] at h2
      change _ = 3 at h2; omega]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬capP = 0 by omega]
    have h30 := recvKeyPanic_blk30 hProg1 hCallResGrow hlink_bnd houtKey_len
      hctr'_ne hlen_36 hCont capP prevPtr hcap_ge4 hcap_lt63 hp_ne hp_bnd
    exact Entails.trans (by sep_perm) h30
  · rw [show ((3#64).ule (BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length) &&
        !BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length - 3#64 == 0#64) = false by
      rw [Bool.and_eq_false_iff, BitVec.ule_eq_decide, Bool.not_eq_false', beq_iff_eq]
      have hsub : (BitVec.ofNat 64 capP - BitVec.ofNat 64 prevBs.length).toNat = capP - prevBs.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases heq3 : capP - prevBs.length = 3
      · right; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsub]; change 3 ≤ _; omega), hsub, heq3]; rfl
      · left; rw [decide_eq_false_iff_not, hsub]; change ¬ (3 ≤ _); omega]
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_steps_block
    have hpot := prevPot_grow_step (oldCap := capP) (reqCap := prevBs.length + 4)
      (maxBase := 151236) (maxCap := 302472) (by omega) (by omega) (by decide) rfl
    have hnc_le : rawVecGrowCapGen 1 capP (prevBs.length + 4) ≤ 302472 :=
      growCap_u8_le_maxCap (maxBase := 151236) (maxCap := 302472) rfl (by omega) (by omega)
    have hnc_ge : prevBs.length + 4 ≤ rawVecGrowCapGen 1 capP (prevBs.length + 4) := by
      unfold rawVecGrowCapGen
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hlen4_bv : (BitVec.ofNat 64 prevBs.length).toNat + (4#64 : BitVec 64).toNat = prevBs.length + 4 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hlink80_bnd : (linkPtr + 80#64).toNat + 16 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 80) (n2 := 16) (by omega)
    have hlink80_8 : linkPtr + 80#64 + 8#64 = linkPtr + 88#64 := addr_add_nat_add linkPtr 80 8
    by_cases hc0 : capP = 0
    · subst hc0
      have hprev_nil : prevBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hprev_nil; dsimp only [List.length_nil] at hpot hnc_le hnc_ge hlen4_bv ⊢
      simp only [↓reduceIte]
      have hCall := hCallResFresh (linkPtr + 80#64) prevPtr paF saF
        (remP + prevPotPhys 302472 0) (remS + prevPotSlots6400 0)
      rw [← hlink80_8, show BitVec.ofNat 64 0 = 0#64 from rfl]
      prog_ext_call! hCall => _
      · rw [hlen4_bv]
        refine ⟨rfl, hlink80_bnd, rfl, rfl, le_rfl, by decide, le_rfl, by omega,
          by rw [Nat.one_mul]; omega, by rw [Nat.one_mul]; omega⟩
      rw [hlink80_8]; simp only [hlen4_bv]
      set cap1 := rawVecGrowCapGen 1 0 (0 + 4)
      ipm enter as [[exists newPtr1, [hnp1, hcap1m, hptr1m, hun1m, hblk1m, hheap1m]], hrest1]
      ipm exit
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜newPtr1 ≠ 0#64 ∧ newPtr1.toNat % 16 = 0 ∧
          newPtr1.toNat + 1 * cap1 ≤ USER_VA_LIMIT ∧ newPtr1.toNat + 1 * cap1 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hnp1_ne, _, _, hnp1_bnd⟩ => ?_
      have hheap1_le : DeserHeap0 γ pl gid0 ma0 m0 paF saF
            (remP + prevPotPhys 302472 0 - poolAllocPhys (1 * cap1))
            (remS + prevPotSlots6400 0 - poolAllocSlots6400 (1 * cap1)) ⊢
          DeserHeap0 γ pl gid0 ma0 m0 paF saF
            (remP + prevPotPhys 302472 cap1) (remS + prevPotSlots6400 cap1) := by
        rw [Nat.one_mul]
        exact Protocol.PoolAlloc5c1.deserHeap0_mono γ pl (by omega) (by omega)
      prog_steps_block
      have h30 := recvKeyPanic_blk30 hProg1 hCallResGrow hlink_bnd houtKey_len
        hctr'_ne hlen_36 hCont cap1 newPtr1 hnc_ge (by omega) hnp1_ne (by simpa using hnp1_bnd)
      refine Entails.trans (by sep_perm : _ ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 0 - poolAllocPhys (1 * cap1))
          (remS + prevPotSlots6400 0 - poolAllocSlots6400 (1 * cap1)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hheap1_le) ?_
      rw [Nat.one_mul]
      have hnil_eq : ptsToUninit newPtr1 cap1 =
          ptsTo newPtr1 .full ([] : List (BitVec 8)) ∗
          ptsToUninit (newPtr1 + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
            (cap1 - ([] : List (BitVec 8)).length) := by
        simp [AtomSep.ptsTo_nil]
      conv => lhs; rw [hnil_eq]
      exact Entails.trans (by sep_cancel) h30
    · simp only [hc0, ↓reduceIte]
      have hCall := hCallResGrow (linkPtr + 80#64) prevPtr prevBs capP paF saF
        (remP + prevPotPhys 302472 capP) (remS + prevPotSlots6400 capP)
      have hcapP_un : ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) =
          ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (1 * capP - prevBs.length) := by
        rw [Nat.one_mul]
      have hcapP_blk : MallocngBlock γ prevPtr capP = MallocngBlock γ prevPtr (1 * capP) := by
        rw [Nat.one_mul]
      rw [← hlink80_8]
      conv => lhs; rw [hcapP_un, hcapP_blk]
      prog_ext_call! hCall => _
      · rw [hlen4_bv]
        refine ⟨rfl, hlink80_bnd, rfl, rfl, le_rfl, by decide, le_rfl, by omega, hp_ne,
          by omega, by omega, by rw [Nat.one_mul]; omega, by rw [Nat.one_mul]; omega⟩
      rw [hlink80_8]; simp only [hlen4_bv]
      set cap1 := rawVecGrowCapGen 1 capP (prevBs.length + 4)
      ipm enter as [[exists newPtr1, [hnp1, hcap1m, hptr1m, hprev1m, hun1m, hblk1m, hheap1m]], hrest1]
      ipm exit
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜newPtr1 ≠ 0#64 ∧ newPtr1.toNat % 16 = 0 ∧
          newPtr1.toNat + 1 * cap1 ≤ USER_VA_LIMIT ∧ newPtr1.toNat + 1 * cap1 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hnp1_ne, _, _, hnp1_bnd⟩ => ?_
      have hheap1_le : DeserHeap0 γ pl gid0 ma0 m0 paF saF
            (remP + prevPotPhys 302472 capP - poolAllocPhys (1 * cap1))
            (remS + prevPotSlots6400 capP - poolAllocSlots6400 (1 * cap1)) ⊢
          DeserHeap0 γ pl gid0 ma0 m0 paF saF
            (remP + prevPotPhys 302472 cap1) (remS + prevPotSlots6400 cap1) := by
        rw [Nat.one_mul]
        exact Protocol.PoolAlloc5c1.deserHeap0_mono γ pl (by omega) (by omega)
      prog_steps_block
      have h30 := recvKeyPanic_blk30 hProg1 hCallResGrow hlink_bnd houtKey_len
        hctr'_ne hlen_36 hCont cap1 newPtr1 hnc_ge (by omega) hnp1_ne (by simpa using hnp1_bnd)
      refine Entails.trans (by sep_perm : _ ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remP + prevPotPhys 302472 capP - poolAllocPhys (1 * cap1))
          (remS + prevPotSlots6400 capP - poolAllocSlots6400 (1 * cap1)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hheap1_le) ?_
      rw [Nat.one_mul]
      exact Entails.trans (by sep_cancel) h30

private theorem recvKeyPanic_advanceLoop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} (F : ShaCompress) (shaInv : SepProp)
    (gid0 ma0 m0 paF saF remBaseP remBaseS : Nat)
    (x0 linkPtr nextPtr : BitVec 64) (idx : BitVec 32) (abortPre : SepProp)
    (prog : ProofLib.Core.V5.MidProg) (ext : ProofLib.Arm64.V4.Arm64EnvCtx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (postK : List ProofLib.V4.Val → SepProp)
    (hExtSym : ext.symAddr = recvKeyPanicSymAddr pl)
    (hProg0 : prog.fns 0 = none) (hProg1 : prog.fns 1 = none) (hProg19 : prog.fns 19 = none)
    (hCallNki : ∀ (o n c : BitVec 64) (next : List (BitVec 8)) (ctr : BitVec 32)
        (paF' saF' remP remS : Nat),
      ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 4 0
        (fun xs => match xs with
          | [o', n', len', c'] =>
              ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧
                next.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
                o.toNat + 36 ≤ 2 ^ 64 ∧ n.toNat + 32 ≤ 2 ^ 64 ∧ c.toNat + 4 ≤ 2 ^ 64 ∧
                384 ≤ remP ∧ 375 ≤ remS⌝ ∗
              ptsToUninit o 36 ∗ ptsTo n .full next ∗ ptsToU32 c .full ctr ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP remS ∗ shaInv
          | _ => ⌜False⌝)
        (fun _ _ =>
          let ctr' := ctr + 1#32
          let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
            (toBEBytes 4 ctr' ++ chainNextInfo) 64
          let next' := genr8r.take 32
          let outKey := (genr8r.drop 32).take 32
          ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
              .ok (next', ctr', (ctr', outKey)) ∧ next'.length = 32 ∧ outKey.length = 32⌝ ∗
          ptsTo n .full next' ∗ ptsToU32 c .full ctr' ∗
          ptsToU32 o .full ctr' ∗ ptsTo (o + 4#64) .full outKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paF' saF' (remP - 384) (remS - 375) ∗ shaInv)))
    (hCallResFresh : ∀ (s oldP : BitVec 64) (paF' saF' remP remS : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP ∧ poolAllocSlots6400 newReq ≤ remS⌝ ∗
              ptsToU64 s .full 0#64 ∗ ptsToU64 (s + 8#64) .full oldP ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP remS
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF' saF'
                  (remP - poolAllocPhys newReq) (remS - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hCallResGrow : ∀ (s oldP : BitVec 64) (bs : List (BitVec 8)) (oldCap paF' saF' remP remS : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let oldReq := 1 * oldCap
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
                1 ≤ oldCap ∧ oldP ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP ∧ poolAllocSlots6400 newReq ≤ remS⌝ ∗
              ptsToU64 s .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (s + 8#64) .full oldP ∗
              ptsTo oldP .full bs ∗
              ptsToUninit (oldP + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              MallocngBlock γ oldP oldReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF' saF' remP remS
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF' saF'
                  (remP - poolAllocPhys newReq) (remS - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hCallPanic166 : ext.calls 19 5 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 5 2 1
      (fun xs => match xs with
        | [a0, _] =>
            ⌜a0 = pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id⌝ ∗ abortPre
        | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝)))
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hovf_idx : 2 ^ 32 - 2001 < idx.toNat - 1) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (nextBs prevBs : List (BitVec 8)) (ctr : BitVec 32)
      (outBuf prevBuf : SepProp),
      ctr.toNat + steps = 2 ^ 32 - 2001 →
      nextBs.length = 32 →
      prevBs.length + 36 * Nat.min steps 1999 ≤ 151236 →
      prevBs.length ≤ capP → capP < 2 ^ 63 → prevPtr ≠ 0#64 → prevPtr.toNat + capP ≤ 2 ^ 64 →
      (outBuf ⊢ |==> ptsToUninit (ab 0 + 8#64) 36) →
      (prevBuf ⊢ |==> (if capP = 0 then emp else
        ptsTo prevPtr .full prevBs ∗
        ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) ∗
        MallocngBlock γ prevPtr capP)) →
      (outBuf ∗ prevBuf ∗
        ptsToU64 (linkPtr + 64#64) .full nextPtr ∗ ptsToU64 (linkPtr + 72#64) .full 32#64 ∗
        ptsTo nextPtr .full nextBs ∗
        ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 capP) ∗
        ptsToU64 (linkPtr + 88#64) .full prevPtr ∗
        ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsToU32 (linkPtr + 104#64) .full ctr ∗
        shaInv ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF
          (remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP)
          (remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP) ∗
        abortPre) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
          prog ext { tlsBase := 0#64 } fun o _ => onExit o)
        ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
        (fun o _ => onExit o) 26
        [ProofLib.V4.Val.int .w64 x0, ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 ctr),
         ProofLib.V4.Val.int .w64 (linkPtr + 104#64),
         ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 2000#32),
         ProofLib.V4.Val.int .w64 linkPtr, ProofLib.V4.Val.int .w64 (ab 0 + 8#64)] := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  have houtPair_bnd : (ab 0 + 8#64).toNat + 36 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 36) (by omega)
  have hctrPtr_bnd : (linkPtr + 104#64).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 104) (n2 := 4) (by omega)
  intro steps; induction steps with
  | zero =>
    intro capP prevPtr nextBs prevBs ctr outBuf prevBuf hsteps hnext_len hbase hcap_le hcap_lt63
      hp_ne hp_bnd houtBuf hprevBuf
    have hctr_ne : ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
    prog_enter; prog_steps_block
    rw [show (ctr + 1#32).ule idx = true by
      rw [BitVec.ule_eq_decide, decide_eq_true_iff, BitVec.toNat_add,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega]
    rw [show (idx - (ctr + 1#32) == 0#32) = false by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg (· + (ctr + 1#32)) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h2; omega]
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ outBuf ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ houtBuf) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
    have hCall := hCallNki (ab 0 + 8#64) nextPtr (linkPtr + 104#64) nextBs ctr paF saF
      (remBaseP + 384 * (0 + 1) + prevPotPhys 302472 capP)
      (remBaseS + 375 * (0 + 1) + prevPotSlots6400 capP)
    prog_ext_call! hCall => _
    · exact ⟨rfl, rfl, rfl, rfl, hnext_len, hctr_ne, houtPair_bnd, hnext_bnd, hctrPtr_bnd,
        by omega, by omega⟩
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨_, hnext'_len, houtKey_len⟩ => ?_)
    prog_steps_block
    rw [show evalOvfPred OvfPred.addU W.w32 (ctr + 1#32) 2000#32 = true by
      dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
      rw [decide_eq_true_iff, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        show (2000#32 : BitVec 32).toNat = 2000 from rfl, Nat.mod_eq_of_lt (by omega)]; omega]
    simp only [↓reduceIte]
    prog_enter; prog_steps_block
    rw [show (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o).symAddr ext 20 =
      pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id from by
      change ext.symAddr 20 = _; rw [hExtSym]; rfl]
    rename_i uVal huTy
    cases uVal with
    | int w v =>
      cases huTy
      prog_ext_call! hCallPanic166 => r
      exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    | bool _ => cases huTy
    | v128 _ => cases huTy
  | succ steps' ih =>
    intro capP prevPtr nextBs prevBs ctr outBuf prevBuf hsteps hnext_len hbase hcap_le hcap_lt63
      hp_ne hp_bnd houtBuf hprevBuf
    have hctr_ne : ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
    prog_enter; prog_steps_block
    rw [show (ctr + 1#32).ule idx = true by
      rw [BitVec.ule_eq_decide, decide_eq_true_iff, BitVec.toNat_add,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega]
    rw [show (idx - (ctr + 1#32) == 0#32) = false by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg (· + (ctr + 1#32)) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h2; omega]
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (outBuf ∗ prevBuf) ∗ _) ?_
    have hboth_bupd : (outBuf ∗ prevBuf) ⊢ |==> (ptsToUninit (ab 0 + 8#64) 36 ∗
        (if capP = 0 then emp else
          ptsTo prevPtr .full prevBs ∗
          ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) ∗
          MallocngBlock γ prevPtr capP)) :=
      Entails.trans (AtomSep.sepConj_mono houtBuf hprevBuf) (AtomSep.bupd_sepConj _ _)
    refine Entails.trans (sepConj_mono_left _ hboth_bupd) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall ..).elim_bupd
    have hCall := hCallNki (ab 0 + 8#64) nextPtr (linkPtr + 104#64) nextBs ctr paF saF
      (remBaseP + 384 * (steps' + 1 + 1) + prevPotPhys 302472 capP)
      (remBaseS + 375 * (steps' + 1 + 1) + prevPotSlots6400 capP)
    prog_ext_call! hCall => _
    · exact ⟨rfl, rfl, rfl, rfl, hnext_len, hctr_ne, houtPair_bnd, hnext_bnd, hctrPtr_bnd,
        by omega, by omega⟩
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨_, hnext'_len, houtKey_len⟩ => ?_)
    let ctr' := ctr + 1#32
    have hctr'_toNat : ctr'.toNat = ctr.toNat + 1 := by
      dsimp only [ctr']
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show remBaseP + 384 * (steps' + 1 + 1) + prevPotPhys 302472 capP - 384 =
          remBaseP + 384 * (steps' + 1) + prevPotPhys 302472 capP by omega,
        show remBaseS + 375 * (steps' + 1 + 1) + prevPotSlots6400 capP - 375 =
          remBaseS + 375 * (steps' + 1) + prevPotSlots6400 capP by omega]
    prog_steps_block
    rw [show evalOvfPred OvfPred.addU W.w32 (ctr + 1#32) 2000#32 = false by
      dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
      rw [decide_eq_false_iff_not, show (2000#32 : BitVec 32).toNat = 2000 from rfl]
      change ¬ (2 ^ 32 ≤ ctr'.toNat + 2000); omega]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    by_cases hkeep : idx ≤ ctr' + 2000#32
    · have hkeep_nat : idx.toNat ≤ ctr'.toNat + 2000 := by
        rw [BitVec.le_def, BitVec.toNat_add, show (2000#32 : BitVec 32).toNat = 2000 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hkeep
        exact hkeep
      rw [show idx.ule (ctr + 2001#32) = true by
        rw [BitVec.ule_eq_decide, decide_eq_true_iff, BitVec.toNat_add,
          show (2001#32 : BitVec 32).toNat = 2001 from rfl, Nat.mod_eq_of_lt (by omega)]; omega]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let genr8r := spqrHkdfWith F (List.replicate 32 0#8) nextBs (toBEBytes 4 ctr' ++ chainNextInfo) 64
      let next' := genr8r.take 32
      let outKey := (genr8r.drop 32).take 32
      have hsteps'_le : steps' + 1 ≤ 1999 := by omega
      have hmin_eq : Nat.min (steps' + 1) 1999 = steps' + 1 := Nat.min_eq_left hsteps'_le
      have hmin'_eq : Nat.min steps' 1999 = steps' := Nat.min_eq_left (by omega)
      have hlen_36 : prevBs.length + 36 ≤ 151236 := by rw [hmin_eq] at hbase; omega
      have hctr'_ne : ctr' + 1#32 ≠ 0#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; omega
      have hout'_bupd : (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey) ⊢
          |==> ptsToUninit (ab 0 + 8#64) 36 := by
        have h1 : ptsToU32 (ab 0 + 8#64) .full ctr' ⊢ |==> ptsToUninit (ab 0 + 8#64) 4 :=
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl (by simp)
        have h2 : ptsTo (ab 0 + 12#64) .full outKey ⊢ |==> ptsToUninit (ab 0 + 12#64) 32 :=
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl (by rw [show outKey.length = 32 from houtKey_len])
        refine Entails.trans (AtomSep.sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
        have hsp := AtomSep.ptsToUninit_split (ab 0 + 8#64) 4 32 (by omega)
        rw [show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4] at hsp
        rw [show (36 : Nat) = 4 + 32 from rfl, hsp]; exact Entails.rfl
      have hpush := recvKeyPanic_push36 (paF := paF) (saF := saF)
        (remP := remBaseP + 384 * (steps' + 1))
        (remS := remBaseS + 375 * (steps' + 1)) (x0 := x0) (linkPtr := linkPtr)
        (idx := idx) (ctr' := ctr') (outKey := outKey) (prog := prog) (ext := ext)
        (ab := ab) (postK := postK) (capP := capP) (prevPtr := prevPtr) (prevBs := prevBs)
        (frame := ptsTo nextPtr .full next' ∗ ptsToU64 (linkPtr + 64#64) .full nextPtr ∗
          ptsToU64 (linkPtr + 72#64) .full 32#64 ∗ shaInv ∗ abortPre)
        hProg1 hCallResFresh hCallResGrow hlink_bnd houtKey_len hctr'_ne hlen_36
        hcap_le hcap_lt63 hp_ne hp_bnd fun cap2 prevPtr2 prevBs2 hlen2 hcap2_le hcap2_lt63 hp2_ne hp2_bnd => by
          have hbase2 : prevBs2.length + 36 * Nat.min steps' 1999 ≤ 151236 := by
            rw [hmin_eq] at hbase; rw [hmin'_eq]; omega
          have hih := ih cap2 prevPtr2 next' prevBs2 ctr'
            (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey)
            (if cap2 = 0 then emp else
              ptsTo prevPtr2 .full prevBs2 ∗
              ptsToUninit (prevPtr2 + BitVec.ofNat 64 prevBs2.length) (cap2 - prevBs2.length) ∗
              MallocngBlock γ prevPtr2 cap2)
            (by omega) hnext'_len hbase2 hcap2_le hcap2_lt63 hp2_ne hp2_bnd hout'_bupd (AtomSep.bupd_intro _)
          simp only [show ¬cap2 = 0 by omega, ↓reduceIte] at hih
          exact Entails.trans (by sep_perm) hih
      rw [show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4]
      exact Entails.trans (by sep_perm) hpush
    · have hkeep_lt : ctr'.toNat + 2000 < idx.toNat := by
        rw [BitVec.le_def, BitVec.toNat_add, show (2000#32 : BitVec 32).toNat = 2000 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hkeep
        omega
      rw [show idx.ule (ctr + 2001#32) = false by
        rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_add,
          show (2001#32 : BitVec 32).toNat = 2001 from rfl, Nat.mod_eq_of_lt (by omega)]; omega]
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [show (ctr + 2#32 == 0#32) = false by
        rw [beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero] at h1; omega]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let genr8r := spqrHkdfWith F (List.replicate 32 0#8) nextBs (toBEBytes 4 ctr' ++ chainNextInfo) 64
      let next' := genr8r.take 32
      let outKey := (genr8r.drop 32).take 32
      have hout'_bupd : (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey) ⊢
          |==> ptsToUninit (ab 0 + 8#64) 36 := by
        have h1 : ptsToU32 (ab 0 + 8#64) .full ctr' ⊢ |==> ptsToUninit (ab 0 + 8#64) 4 :=
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl (by simp)
        have h2 : ptsTo (ab 0 + 12#64) .full outKey ⊢ |==> ptsToUninit (ab 0 + 12#64) 32 :=
          AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl (by rw [show outKey.length = 32 from houtKey_len])
        refine Entails.trans (AtomSep.sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
        have hsp := AtomSep.ptsToUninit_split (ab 0 + 8#64) 4 32 (by omega)
        rw [show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4] at hsp
        rw [show (36 : Nat) = 4 + 32 from rfl, hsp]; exact Entails.rfl
      have hbase' : prevBs.length + 36 * Nat.min steps' 1999 ≤ 151236 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 36
          (by simp only [Nat.min_def]; split <;> split <;> omega)) _) hbase
      have hih := ih capP prevPtr next' prevBs ctr'
        (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 12#64) .full outKey)
        (if capP = 0 then emp else
          ptsTo prevPtr .full prevBs ∗
          ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) ∗
          MallocngBlock γ prevPtr capP)
        (by omega) hnext'_len hbase' hcap_le hcap_lt63 hp_ne hp_bnd hout'_bupd (AtomSep.bupd_intro _)
      rw [show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4]
      exact Entails.trans (by sep_perm) hih

private theorem recvKeyPanic_blk4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} (F : ShaCompress) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor' saFloor' : Nat) (x0 x1 x2 : BitVec 64) (ch : Chain)
    (idx : BitVec 32) (abortPre heapPre : SepProp)
    (prog : ProofLib.Core.V5.MidProg) (ext : ProofLib.Arm64.V4.Arm64EnvCtx)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (postK : List ProofLib.V4.Val → SepProp)
    (epochIndex : Nat) (targetLink : CryptoVerification.LibsignalSpqrV1.ChainEpoch)
    (hExtSym : ext.symAddr = recvKeyPanicSymAddr pl)
    (hProg0 : prog.fns 0 = none) (hProg1 : prog.fns 1 = none) (hProg19 : prog.fns 19 = none)
    (hCallNki : ∀ (o n c : BitVec 64) (next : List (BitVec 8)) (ctr : BitVec 32)
        (paF saF remP remS : Nat),
      ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 4 0
        (fun xs => match xs with
          | [o', n', len', c'] =>
              ⌜o' = o ∧ n' = n ∧ len' = 32#64 ∧ c' = c ∧
                next.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
                o.toNat + 36 ≤ 2 ^ 64 ∧ n.toNat + 32 ≤ 2 ^ 64 ∧ c.toNat + 4 ≤ 2 ^ 64 ∧
                384 ≤ remP ∧ 375 ≤ remS⌝ ∗
              ptsToUninit o 36 ∗ ptsTo n .full next ∗ ptsToU32 c .full ctr ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF saF remP remS ∗ shaInv
          | _ => ⌜False⌝)
        (fun _ _ =>
          let ctr' := ctr + 1#32
          let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
            (toBEBytes 4 ctr' ++ chainNextInfo) 64
          let next' := genr8r.take 32
          let outKey := (genr8r.drop 32).take 32
          ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
              .ok (next', ctr', (ctr', outKey)) ∧ next'.length = 32 ∧ outKey.length = 32⌝ ∗
          ptsTo n .full next' ∗ ptsToU32 c .full ctr' ∗
          ptsToU32 o .full ctr' ∗ ptsTo (o + 4#64) .full outKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paF saF (remP - 384) (remS - 375) ∗ shaInv)))
    (hCallResFresh : ∀ (s oldP : BitVec 64) (paF saF remP remS : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP ∧ poolAllocSlots6400 newReq ≤ remS⌝ ∗
              ptsToU64 s .full 0#64 ∗ ptsToU64 (s + 8#64) .full oldP ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF saF remP remS
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF saF
                  (remP - poolAllocPhys newReq) (remS - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hCallResGrow : ∀ (s oldP : BitVec 64) (bs : List (BitVec 8)) (oldCap paF saF remP remS : Nat),
      ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 5 0
        (fun xs => match xs with
          | [s', lenV, addV, alV, szV] =>
              let oldReq := 1 * oldCap
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ⌜s' = s ∧ s.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
                1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
                1 ≤ oldCap ∧ oldP ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
                poolAllocPhys newReq ≤ remP ∧ poolAllocSlots6400 newReq ≤ remS⌝ ∗
              ptsToU64 s .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (s + 8#64) .full oldP ∗
              ptsTo oldP .full bs ∗
              ptsToUninit (oldP + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              MallocngBlock γ oldP oldReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 paF saF remP remS
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, lenV, addV, _, _] =>
              let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
              let newReq := 1 * newCap
              ∃ₛ newPtr : BitVec 64,
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsToU64 s .full (BitVec.ofNat 64 newCap) ∗
                ptsToU64 (s + 8#64) .full newPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                MallocngBlock γ newPtr newReq ∗
                DeserHeap0 γ pl gid0 ma0 m0 paF saF
                  (remP - poolAllocPhys newReq) (remS - poolAllocSlots6400 newReq)
          | _ => emp)))
    (hCallPanic : ∀ loc : Fin 3,
      let locPtr := match loc with
        | 0 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id
        | 1 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id
        | 2 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id
      ext.calls 19 5 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 5 2 1
        (fun xs => match xs with | [a0, _] => ⌜a0 = locPtr⌝ ∗ abortPre | _ => ⌜False⌝)
        (fun _ _ => ⌜False⌝)))
    (hHeapEnter : heapPre ⊢ shaInv ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor' saFloor'
      CHAIN_RECV_KEY_POOL_PHYS (6400 * CHAIN_RECV_KEY_POOL_SLOTS))
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hepoch_ok : ch.epochIdx x2 = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hnext_len : targetLink.recv.next.length = 32)
    (hmod36 : targetLink.recv.prev.data.length % 36 = 0)
    (hprev_79236 : targetLink.recv.prev.data.length ≤ 79236)
    (hmaxOoo : ch.params.maxOooKeysOrDefault = 2000#32)
    (hmaxJump : ch.params.maxJumpOrDefault = 25000#32)
    (hcases : (idx < targetLink.recv.ctr ∧ 2 ^ 32 ≤ 2000 + idx.toNat) ∨
       (targetLink.recv.ctr < idx ∧ idx - targetLink.recv.ctr ≤ 25000#32 ∧
         (2 ^ 32 ≤ targetLink.recv.ctr.toNat + 2000 ∨
          (targetLink.recv.ctr.toNat + 2000 < 2 ^ 32 ∧ 2 ^ 32 - 2001 < idx.toNat - 1)))) :
    (ChainOwn (MallocngBlock γ) x1 .full ch ∗ ptsToUninit x0 32 ∗
      heapPre ∗ abortPre ∗ ptsToUninit (ab 0) 48) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch ProofLib.V4.LeakModel.erased
        prog ext { tlsBase := 0#64 } fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK
      (fun o _ => onExit o) 4
      [ProofLib.V4.Val.int .w64 x1, ProofLib.V4.Val.int .w64 x2, ProofLib.V4.Val.int .w64 x0,
       ProofLib.V4.Val.int .w64 (BitVec.zeroExtend 64 idx)] := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  obtain ⟨hng_cur, hback_lt, hepoch_eq, hidx_lt⟩ := epochIdx_ok_bounds hepoch_ok
  have hle_cur : x2 ≤ ch.currentEpoch := by
    dsimp only [GT.gt] at hng_cur; rw [BitVec.lt_def] at hng_cur; rw [BitVec.le_def]; omega
  simp only [ChainOwn, vecDequeChainEpochOwn_eq_exists_cap, vecDequeWithCap_eq_exists_at]
  ipm enter as [exists padSelf, [_, exists cap, exists head, exists bufPtr, hvd, hnextR, hcur, hsend, hmj, hmoo, hdir, hpad], hsretU, hheap, habort, habU]
  ipm exit
  obtain ⟨Body, hBody_eq, hvd_eq, _⟩ :=
    unpack_vecDequeAt (MallocngBlock γ) x1 bufPtr cap head ch.links
  rw [hvd_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x1.toNat + 32 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
  obtain ⟨_, Rfocus, hex_focus, _⟩ := vecDequeAt_focus_nth (MallocngBlock γ) x1 bufPtr cap
    head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
  refine Entails.trans (by sep_perm : _ ⊢ Body ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by rw [hBody_eq]; exact hex_focus)) ?_
  let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
  have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]
  conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
  rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
    show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
    show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
  conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
  ipm enter as [[[[_, hsendDir, exists padR, [_, hnextDir, exists capP, exists prevPtr, [hprevP, hcapPm, hprevPtrm, hprevLenm, hprevBuf], hctrm, hpadRm]], hRf], hrest]]
  ipm exit
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(linkPtr + 0x50#64).toNat + 24 ≤ 2 ^ 64 ∧ targetLink.recv.prev.data.length ≤ capP ∧
      capP < 2 ^ 63 ∧ prevPtr ≠ 0#64 ∧ prevPtr.toNat + capP ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩ => ?_
  rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
    show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]
  prog_enter; prog_steps_block
  rw [show x2.ule ch.currentEpoch = true by rw [BitVec.ule_eq_decide, decide_eq_true_iff]; exact hle_cur]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  have hlt_links : ¬ BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - x2 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show (BitVec.ofNat 64 ch.links.length).ule (ch.currentEpoch - x2) = false by
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]; exact hlt_links]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [show evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 ch.links.length) (~~~(ch.currentEpoch - x2)) = true by
    dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
    rw [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]; omega]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [mvn_add_epochIdx hle_cur hback_lt (by omega), ← hepoch_eq]
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
  have hlink_eq : bufPtr +
      (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex -
        if (!(BitVec.ofNat 64 cap).ule (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex)) = true
          then 0#64 else BitVec.ofNat 64 cap) * 112#64 = linkPtr := by
    have hule : ∀ a b : BitVec 64, (!b.ule a) = decide (a < b) := by
      intro a b; rw [BitVec.ule_eq_decide]
      by_cases h : b.toNat ≤ a.toNat
      · simp [h, BitVec.lt_def, Nat.not_lt.mpr h]
      · simp [h, BitVec.lt_def, Nat.lt_of_not_ge h]
    rw [hule, show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
      intro b x y; cases b <;> rfl]
    exact hcsel_madd
  prog_enter; prog_steps_block 5; prog_pure_n 19
  rw [hlink_eq]
  prog_steps_block
  rcases hcases with ⟨hlt_ctr, hovf1⟩ | ⟨hgt_ctr, hjump_le, h23⟩
  · -- Case 1: idx < targetLink.recv.ctr, 2^32 ≤ 2000 + idx.toNat (panic loc155 at 0x4d8)
    rw [show targetLink.recv.ctr.ule idx = false by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
      rw [BitVec.lt_def] at hlt_ctr; omega]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show ((4294967295#32 &&& 255#32) == 0#32) = false by decide,
      show BitVec.zeroExtend 64 (4294967295#32 &&& 255#32) = 255#64 by decide]
    prog_enter; prog_steps_block
    have hab_s1 : ptsToUninit (ab 0) 48 =
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32 := by
      rw [show (48 : Nat) = 8 + 40 from rfl, AtomSep.ptsToUninit_split (ab 0) 8 40 (by omega),
        show (40 : Nat) = 8 + 32 from rfl, AtomSep.ptsToUninit_split (ab 0 + 8#64) 8 32 (by omega),
        show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 from addr_add_nat_add (ab 0) 8 8]
    conv => lhs; rw [hab_s1]
    prog_enter; prog_steps_block
    rw [mulhU_div36_mul36 (by omega) hmod36, BitVec.sub_self]
    simp only [show (0#64 == 0#64) = true by decide, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hmoo_eq : (if (ch.params.maxOooKeys == 0#32) = true then 2000#32 else ch.params.maxOooKeys) = 2000#32 := by
      unfold ChainParamsPB.maxOooKeysOrDefault at hmaxOoo
      by_cases hz : ch.params.maxOooKeys = 0#32
      · simp [hz]
      · have hgt0 : ch.params.maxOooKeys > 0#32 := by
          dsimp only [GT.gt]; rw [BitVec.lt_def]
          have : ch.params.maxOooKeys.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
          exact Nat.pos_of_ne_zero this
        simpa [hz, hgt0] using hmaxOoo
    rw [hmoo_eq, show evalOvfPred OvfPred.addU W.w32 2000#32 idx = true by
      dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
      rw [decide_eq_true_iff, show (2000#32 : BitVec 32).toNat = 2000 from rfl]; omega]
    simp only [↓reduceIte]
    prog_enter; prog_steps_block
    rw [show (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o).symAddr ext 23 =
      pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id from by
      change ext.symAddr 23 = _; rw [hExtSym]; rfl]
    have hCall := hCallPanic 0
    prog_ext_call! hCall => r
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
  · -- Case 2 & 3: targetLink.recv.ctr < idx
    have hctr_lt_idx : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt_ctr
    have hctr_ule_idx : targetLink.recv.ctr.ule idx = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_iff]; omega
    rw [hctr_ule_idx]
    rw [show (idx - targetLink.recv.ctr == 0#32) = false by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg (· + targetLink.recv.ctr) h
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      have h2 := congrArg BitVec.toNat h1; omega]
    simp only [↓reduceIte, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true,
      show ((1#32 &&& 255#32) == 0#32) = false by decide,
      show BitVec.zeroExtend 64 (1#32 &&& 255#32) = 1#64 by decide]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    rw [hctr_ule_idx]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hmj_eq : (if (ch.params.maxJump == 0#32) = true then 25000#32 else ch.params.maxJump) = 25000#32 := by
      unfold ChainParamsPB.maxJumpOrDefault at hmaxJump
      by_cases hz : ch.params.maxJump = 0#32
      · simp [hz]
      · have hgt0 : ch.params.maxJump > 0#32 := by
          dsimp only [GT.gt]; rw [BitVec.lt_def]
          have : ch.params.maxJump.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
          exact Nat.pos_of_ne_zero this
        simpa [hz, hgt0] using hmaxJump
    have hmoo_eq : (if (ch.params.maxOooKeys == 0#32) = true then 2000#32 else ch.params.maxOooKeys) = 2000#32 := by
      unfold ChainParamsPB.maxOooKeysOrDefault at hmaxOoo
      by_cases hz : ch.params.maxOooKeys = 0#32
      · simp [hz]
      · have hgt0 : ch.params.maxOooKeys > 0#32 := by
          dsimp only [GT.gt]; rw [BitVec.lt_def]
          have : ch.params.maxOooKeys.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq h0)
          exact Nat.pos_of_ne_zero this
        simpa [hz, hgt0] using hmaxOoo
    rw [hmj_eq, show ((25000#32).ule (idx - targetLink.recv.ctr) &&
        !(idx - targetLink.recv.ctr - 25000#32 == 0#32)) = false by
      rw [Bool.and_eq_false_iff, BitVec.ule_eq_decide]
      by_cases heq : idx - targetLink.recv.ctr = 25000#32
      · right; simp [heq]
      · left; rw [decide_eq_false_iff_not]
        rw [BitVec.le_def] at hjump_le
        intro hge; apply heq; apply BitVec.eq_of_toNat_eq; omega]
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [hmoo_eq]
    rcases h23 with hovf2 | ⟨hno_ovf2, hovf3⟩
    · -- Case 2: 2^32 ≤ ctr + 2000 (panic loc164 at 0x4f0)
      rw [show evalOvfPred OvfPred.addU W.w32 targetLink.recv.ctr 2000#32 = true by
        dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
        rw [decide_eq_true_iff, show (2000#32 : BitVec 32).toNat = 2000 from rfl]; omega]
      simp only [↓reduceIte]
      prog_enter; prog_steps_block
      rw [show (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o).symAddr ext 25 =
        pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id from by
        change ext.symAddr 25 = _; rw [hExtSym]; rfl]
      have hCall := hCallPanic 1
      prog_ext_call! hCall => r
      exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
    · -- Case 3: ctr + 2000 < 2^32 ∧ 2^32 - 2001 < idx - 1 (advance loop → panic loc166 at 0x4c0)
      rw [show evalOvfPred OvfPred.addU W.w32 targetLink.recv.ctr 2000#32 = false by
        dsimp only [evalOvfPred, W.bits, BitVec.uaddOverflow]
        rw [decide_eq_false_iff_not, show (2000#32 : BitVec 32).toNat = 2000 from rfl]; omega]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hblk22 : ∀ (prevBs : List (BitVec 8)) (prevBuf : SepProp),
          prevBs.length ≤ capP →
          prevBs.length + 36 * Nat.min ((2 ^ 32 - 2001) - targetLink.recv.ctr.toNat) 1999 ≤ 151236 →
          (prevBuf ⊢ |==> (if capP = 0 then emp else
            ptsTo prevPtr .full prevBs ∗
            ptsToUninit (prevPtr + BitVec.ofNat 64 prevBs.length) (capP - prevBs.length) ∗
            MallocngBlock γ prevPtr capP)) →
          (ptsToU64 (linkPtr + 96#64) .full (BitVec.ofNat 64 prevBs.length) ∗
            SpqrByteVecOwn (MallocngBlock γ) (linkPtr + 56#64) .full targetLink.recv.next ∗
            ptsToU64 (linkPtr + 80#64) .full (BitVec.ofNat 64 capP) ∗
            ptsToU64 (linkPtr + 88#64) .full prevPtr ∗
            ptsToU32 (linkPtr + 104#64) .full targetLink.recv.ctr ∗
            prevBuf ∗ heapPre ∗ abortPre ∗ ptsToUninit (ab 0) 48) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o)
            .erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK (fun o _ => onExit o) 22
            [Val.int .w64 x1, Val.int .w64 x0, Val.int .w64 (BitVec.zeroExtend 64 idx),
             Val.int .w64 (BitVec.zeroExtend 64 targetLink.recv.ctr),
             Val.int .w64 (linkPtr + 104#64), Val.int .w64 (BitVec.zeroExtend 64 2000#32),
             Val.int .w64 linkPtr] := by
        intro prevBs prevBuf hprevBs_le hprevBs_base hprevBuf
        prog_enter; prog_steps_block
        rw [add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx) hctr_lt_idx)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        conv in SpqrByteVecOwn _ (linkPtr + 56#64) _ _ => unfold SpqrByteVecOwn
        ipm enter as [hprevLen, exists capN, exists nextPtr, [hnextP, hcapNm, hnextPtrm, hnextLenm, hnextBuf],
          hcapPm, hprevPtrm, hctrm, hprevBufH, hheapH, habortH, habUH]
        ipm exit
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜(linkPtr + 56#64).toNat + 24 ≤ 2 ^ 64 ∧ targetLink.recv.next.length ≤ capN ∧
            capN < 2 ^ 63 ∧ nextPtr ≠ 0#64 ∧ nextPtr.toNat + capN ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun ⟨_, hnext_le, _, _, hnext_cap_bnd⟩ => ?_
        simp only [show capN ≠ 0 by omega, ↓reduceIte]
        rw [show linkPtr + 56#64 + 8#64 = linkPtr + 64#64 from addr_add_nat_add linkPtr 56 8,
          show linkPtr + 56#64 + 16#64 = linkPtr + 72#64 from addr_add_nat_add linkPtr 56 16,
          hnext_len, show BitVec.ofNat 64 32 = 32#64 from rfl]
        have hab_s : ptsToUninit (ab 0) 48 =
            ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 36 ∗ ptsToUninit (ab 0 + 44#64) 4 := by
          rw [show (48 : Nat) = 8 + 40 from rfl, AtomSep.ptsToUninit_split (ab 0) 8 40 (by omega),
            show (40 : Nat) = 36 + 4 from rfl, AtomSep.ptsToUninit_split (ab 0 + 8#64) 36 4 (by omega),
            show ab 0 + 8#64 + 36#64 = ab 0 + 44#64 from addr_add_nat_add (ab 0) 8 36]
        conv => lhs; rw [hab_s]
        refine Entails.trans (by sep_perm : _ ⊢ heapPre ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hHeapEnter) ?_
        have hjump_nat : idx.toNat - targetLink.recv.ctr.toNat ≤ 25000 := by
          rw [BitVec.le_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] at hjump_le
          exact hjump_le
        let steps := (2 ^ 32 - 2001) - targetLink.recv.ctr.toNat
        have hsteps_le : steps ≤ 24998 := by dsimp only [steps]; omega
        have hpp := prevPotPhys_le 302472 capP
        have hps := prevPotSlots6400_le capP
        have hPhysDef : CHAIN_RECV_KEY_POOL_PHYS = 12000000 := rfl
        have hSlotsDef : CHAIN_RECV_KEY_POOL_SLOTS = 1620 := rfl
        let remBaseP := CHAIN_RECV_KEY_POOL_PHYS - (384 * (steps + 1) + prevPotPhys 302472 capP)
        let remBaseS := 6400 * CHAIN_RECV_KEY_POOL_SLOTS - (375 * (steps + 1) + prevPotSlots6400 capP)
        have hP_le : 384 * (steps + 1) + prevPotPhys 302472 capP ≤ CHAIN_RECV_KEY_POOL_PHYS := by
          rw [hPhysDef]
          have h1 : 384 * (steps + 1) ≤ 384 * 24999 := Nat.mul_le_mul_left 384 (Nat.succ_le_succ hsteps_le)
          exact Nat.le_trans (Nat.add_le_add h1 hpp) (by decide)
        have hS_le : 375 * (steps + 1) + prevPotSlots6400 capP ≤ 6400 * CHAIN_RECV_KEY_POOL_SLOTS := by
          rw [hSlotsDef]
          have h1 : 375 * (steps + 1) ≤ 375 * 24999 := Nat.mul_le_mul_left 375 (Nat.succ_le_succ hsteps_le)
          exact Nat.le_trans (Nat.add_le_add h1 hps) (by decide)
        have hP_eq : remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP = CHAIN_RECV_KEY_POOL_PHYS := by
          dsimp only [remBaseP]; rw [Nat.add_assoc]; exact Nat.sub_add_cancel hP_le
        have hS_eq : remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP = 6400 * CHAIN_RECV_KEY_POOL_SLOTS := by
          dsimp only [remBaseS]; rw [Nat.add_assoc]; exact Nat.sub_add_cancel hS_le
        have hloop := recvKeyPanic_advanceLoop (onExit := onExit) F shaInv gid0 ma0 m0 paFloor' saFloor'
          remBaseP remBaseS x0 linkPtr nextPtr idx abortPre prog ext ab postK
          hExtSym hProg0 hProg1 hProg19 hCallNki hCallResFresh hCallResGrow (hCallPanic 2)
          hab_bnd hlink_bnd (by omega) hovf3
          steps capP prevPtr targetLink.recv.next prevBs targetLink.recv.ctr
          (ptsToUninit (ab 0 + 8#64) 36) prevBuf
          (by dsimp only [steps]; omega) hnext_len hprevBs_base hprevBs_le hcapP_lt63 hprev_ne hprev_bnd
          (AtomSep.bupd_intro _) hprevBuf
        rw [hP_eq, hS_eq] at hloop
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hloop)
      by_cases hclear : targetLink.recv.ctr + 2000#32 < idx
      · rw [show ((targetLink.recv.ctr + 2000#32).ule idx && !idx - (targetLink.recv.ctr + 2000#32) == 0#32) = true by
          rw [Bool.and_eq_true, BitVec.ule_eq_decide, decide_eq_true_iff, Bool.not_eq_true',
            beq_eq_false_iff_ne]
          have hlt := BitVec.lt_def.mp hclear
          refine ⟨by omega, fun h => ?_⟩
          have h1 := congrArg (· + (targetLink.recv.ctr + 2000#32)) h
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
          have h2 := congrArg BitVec.toNat h1; omega]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        have hclr_bupd :
            (if capP = 0 then emp else
              ptsTo prevPtr .full targetLink.recv.prev.data ∗
              ptsToUninit (prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length)
                (capP - targetLink.recv.prev.data.length) ∗ MallocngBlock γ prevPtr capP) ⊢
            |==> (if capP = 0 then emp else
              ptsTo prevPtr .full ([] : List (BitVec 8)) ∗
              ptsToUninit (prevPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                (capP - ([] : List (BitVec 8)).length) ∗ MallocngBlock γ prevPtr capP) := by
          by_cases hc0 : capP = 0
          · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
          · simp only [hc0, ↓reduceIte, List.length_nil,
              BitVec.add_zero, Nat.sub_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
            refine Entails.trans (AtomSep.sepConj_mono_left _
              (AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl rfl)) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            have hmerge := AtomSep.ptsToUninit_split prevPtr targetLink.recv.prev.data.length
              (capP - targetLink.recv.prev.data.length) (by omega)
            rw [Nat.add_sub_of_le hprev_le] at hmerge
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit prevPtr targetLink.recv.prev.data.length ∗
               ptsToUninit (prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length)
                 (capP - targetLink.recv.prev.data.length)) ∗ MallocngBlock γ prevPtr capP) ?_
            rw [← hmerge]; exact Entails.rfl
        have h22 := hblk22 [] _ (Nat.zero_le _)
          (by dsimp only [List.length_nil]
              have hmin : Nat.min ((2 ^ 32 - 2001) - targetLink.recv.ctr.toNat) 1999 ≤ 1999 :=
                Nat.min_le_right _ _
              omega)
          hclr_bupd
        dsimp only [List.length_nil] at h22
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) h22)
      · rw [show ((targetLink.recv.ctr + 2000#32).ule idx && !idx - (targetLink.recv.ctr + 2000#32) == 0#32) = false by
          rw [Bool.and_eq_false_iff, BitVec.ule_eq_decide, Bool.not_eq_false', beq_iff_eq]
          by_cases heq : idx = targetLink.recv.ctr + 2000#32
          · right; simp [heq]
          · left; rw [decide_eq_false_iff_not]; intro hle
            apply hclear; rw [BitVec.lt_def]
            have hne : idx.toNat ≠ (targetLink.recv.ctr + 2000#32).toNat :=
              fun h => heq (BitVec.eq_of_toNat_eq h)
            omega]
        simp only [Bool.not_false, ↓reduceIte]
        have h22 := hblk22 targetLink.recv.prev.data _ hprev_le
          (by have hmin : Nat.min ((2 ^ 32 - 2001) - targetLink.recv.ctr.toNat) 1999 ≤ 1999 :=
                Nat.min_le_right _ _
              omega)
          (AtomSep.bupd_intro _)
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) h22)

section SharedPanicProof
attribute [local irreducible] spqrHkdfWith

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [hpers : SepPersistent ctx] {γ : GName} {heapP : Nat → Nat → SepProp}
  {authKey : List (BitVec 8)} {dir : Direction} {secret : Nat → List (BitVec 8)}
  {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat}
  (F : ShaCompress) (shaInv : SepProp) (env : SpqrPoolEnv onExit pl ctx γ)
  (gid0 ma0 m0 paFloor saFloor : Nat) (sretPtr selfPtr : BitVec 64) (ch : Chain)
  (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa hs sn : Nat)
  (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
  (hstack : chainRecvKeyPanicPoolSN hs ≤ sn)
  (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
  (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
  (hro : ctx ⊢ CliSpqrPanicRoCtx pl) (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
  (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
  (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
  (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
  (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
  (hhkdf : ∀ dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceCallSpec F shaInv dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
  (hp : CliPanicLocContracts onExit pl ctx heapP abortPre)

include hpers hok hsmall hstack hpl hpl_spqr hctx hro_cst32 hro hcode_cat hven_cat_shim
  hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hhkdf hp

/-- Pooled location-aware `AbiCallOk` panic contract (`12,000,000` B / `1,620` slots) for
`chainRecvKeyAtom` (`Chain::recv_key`) on `mSharedSha` under `ChainOk` and `RecvSmallTight`. -/
theorem chain_recv_key_panic_shared_ok :
    let m := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeyPanicPoolSpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx abortPre
        pa sa CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS sn) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CliV5SpqrChainRecvKeyDecomp
    (cliSpqrChainRecvKey_ccTable cliSpqrChainRecvKey_cc cliSpqrChainRecvKey_hints) in
  intro m
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hraw : ctx ⊢ Spqr.RawVec.SpqrRawVecCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx
      (Entails.trans env.hrt (by unfold Runtime.Spec.RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs env.hplR.sym_memcpy)
  have hlocs := cliSpqrPanic_loc_contexts hpl_spqr hro
  let maxCS : Nat := Nat.max PANIC_HOOK_STACK (Nat.max (176 + (96 + 4880) + hs + 1680) (112 + 4960))
  have hstk0 : 128 + maxCS ≤ sn := recvKeyPanic_stk_le hstack
  have hven : ctx ⊢ AtomLiveVeneersLoaded chainRecvKeyAtom recvKeyPanicHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rcases recvKeyPanic_live_relocs r hr hkind hlive with
        h | h | h | h | h | h <;> rw [h]
      · exact hpl.ven_recv_nki1
      · exact hpl.ven_recv_reserve1
      · exact hpl.ven_recv_reserve2
      · exact hpl_spqr.no_ven_recv_panic_166
      · exact hpl_spqr.no_ven_recv_panic_155
      · exact hpl_spqr.no_ven_recv_panic_164)
  let symAddr := recvKeyPanicSymAddr pl
  let stackOf : SymId → Nat
    | 0 => 176 + (96 + 4880) + hs + 1680
    | 1 => 112 + 4960
    | 19 => PANIC_HOOK_STACK
    | 26 => 128 + maxCS
    | _ => 0
  let ext0 := Arm64EnvCtx.empty symAddr cliSpqrChainRecvKey_ccTable
  let ext1 := ext0.withCallFam 0 1
    fun p : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × BitVec 32 × Nat × Nat × Nat × Nat =>
    mkV4GprSpec 1 4 0
      (fun xs => match xs with
        | [o, n, len, c] =>
            ⌜o = p.1 ∧ n = p.2.1 ∧ len = 32#64 ∧ c = p.2.2.1 ∧
              p.2.2.2.1.length = 32 ∧ p.2.2.2.2.1 ≠ 0xffffffff#32 ∧
              p.1.toNat + 36 ≤ 2 ^ 64 ∧ p.2.1.toNat + 32 ≤ 2 ^ 64 ∧ p.2.2.1.toNat + 4 ≤ 2 ^ 64 ∧
              384 ≤ p.2.2.2.2.2.2.2.1 ∧ 375 ≤ p.2.2.2.2.2.2.2.2⌝ ∗
            ptsToUninit p.1 36 ∗ ptsTo p.2.1 .full p.2.2.2.1 ∗ ptsToU32 p.2.2.1 .full p.2.2.2.2.1 ∗
            DeserHeap0 γ pl gid0 ma0 m0 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
              p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 ∗ shaInv
        | _ => ⌜False⌝)
      (fun _ _ =>
        let ctr' := p.2.2.2.2.1 + 1#32
        let genr8r := spqrHkdfWith F (List.replicate 32 0#8) p.2.2.2.1
          (toBEBytes 4 ctr' ++ chainNextInfo) 64
        let next' := genr8r.take 32
        let outKey := (genr8r.drop 32).take 32
        ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) p.2.2.2.1 p.2.2.2.2.1 =
            .ok (next', ctr', (ctr', outKey)) ∧ next'.length = 32 ∧ outKey.length = 32⌝ ∗
        ptsTo p.2.1 .full next' ∗ ptsToU32 p.2.2.1 .full ctr' ∗
        ptsToU32 p.1 .full ctr' ∗ ptsTo (p.1 + 4#64) .full outKey ∗
        DeserHeap0 γ pl gid0 ma0 m0 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
          (p.2.2.2.2.2.2.2.1 - 384) (p.2.2.2.2.2.2.2.2 - 375) ∗ shaInv)
  let ext2 := ext1.withCallFam 1 2
    fun p : BitVec 64 × BitVec 64 × Nat × Nat × Nat × Nat =>
    mkV4GprSpec 2 5 0
      (fun xs => match xs with
        | [s, lenV, addV, alV, szV] =>
            let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
            let newReq := 1 * newCap
            ⌜s = p.1 ∧ p.1.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
              1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ newReq ≤ 2 ^ 30 ∧
              poolAllocPhys newReq ≤ p.2.2.2.2.1 ∧ poolAllocSlots6400 newReq ≤ p.2.2.2.2.2⌝ ∗
            ptsToU64 p.1 .full 0#64 ∗ ptsToU64 (p.1 + 8#64) .full p.2.1 ∗
            DeserHeap0 γ pl gid0 ma0 m0 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, lenV, addV, _, _] =>
            let newCap := rawVecGrowCapGen 1 0 (lenV.toNat + addV.toNat)
            let newReq := 1 * newCap
            ∃ₛ newPtr : BitVec 64,
              ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
              ptsToU64 p.1 .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (p.1 + 8#64) .full newPtr ∗
              ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 p.2.2.1 p.2.2.2.1
                (p.2.2.2.2.1 - poolAllocPhys newReq) (p.2.2.2.2.2 - poolAllocSlots6400 newReq)
        | _ => emp)
  let ext3 := ext2.withCallFam 1 2
    fun p : BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat × Nat × Nat × Nat =>
    mkV4GprSpec 2 5 0
      (fun xs => match xs with
        | [s, lenV, addV, alV, szV] =>
            let oldCap := p.2.2.2.1
            let oldReq := 1 * oldCap
            let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
            let newReq := 1 * newCap
            ⌜s = p.1 ∧ p.1.toNat + 16 ≤ 2 ^ 64 ∧ alV = 1#64 ∧ szV = 1#64 ∧
              1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
              1 ≤ oldCap ∧ p.2.1 ≠ 0#64 ∧ p.2.2.1.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
              poolAllocPhys newReq ≤ p.2.2.2.2.2.2.1 ∧ poolAllocSlots6400 newReq ≤ p.2.2.2.2.2.2.2⌝ ∗
            ptsToU64 p.1 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (p.1 + 8#64) .full p.2.1 ∗
            ptsTo p.2.1 .full p.2.2.1 ∗
            ptsToUninit (p.2.1 + BitVec.ofNat 64 p.2.2.1.length) (oldReq - p.2.2.1.length) ∗
            MallocngBlock γ p.2.1 oldReq ∗
            DeserHeap0 γ pl gid0 ma0 m0 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, lenV, addV, _, _] =>
            let oldCap := p.2.2.2.1
            let newCap := rawVecGrowCapGen 1 oldCap (lenV.toNat + addV.toNat)
            let newReq := 1 * newCap
            ∃ₛ newPtr : BitVec 64,
              ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
              ptsToU64 p.1 .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (p.1 + 8#64) .full newPtr ∗
              ptsTo newPtr .full p.2.2.1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 p.2.2.1.length) (newReq - p.2.2.1.length) ∗
              MallocngBlock γ newPtr newReq ∗
              DeserHeap0 γ pl gid0 ma0 m0 p.2.2.2.2.1 p.2.2.2.2.2.1
                (p.2.2.2.2.2.2.1 - poolAllocPhys newReq)
                (p.2.2.2.2.2.2.2 - poolAllocSlots6400 newReq)
        | _ => emp)
  let ext := ext3.withCallFam 19 5
    fun loc : Fin 3 =>
    let locPtr := match loc with
      | 0 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id
      | 1 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id
      | 2 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id
    mkV4GprSpec 5 2 1
      (fun xs => match xs with | [x0, _] => ⌜x0 = locPtr⌝ ∗ abortPre | _ => ⌜False⌝)
      (fun _ _ => ⌜False⌝)
  have hExtSym : ext.symAddr = symAddr := rfl
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (arm64ExtSound_empty symAddr cliSpqrChainRecvKey_ccTable stackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [nextKeyInternalPoolSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => next_key_internal_pool_atom_ok F shaInv env p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        gid0 ma0 m0 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 hs
        hpl hctx hro_cst32 hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
        hmemcpy hhkdf)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p => spqrDoReservePoolFreshSpec γ pl p.1 p.2.1 1 1 gid0 ma0 m0
        p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      hExt1 rfl (fun _ => by change 112 + 4880 ≤ 112 + 4960; omega)
      (fun p rb => by dsimp only [spqrDoReservePoolFreshSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun p rb _ => by dsimp only [spqrDoReservePoolFreshSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun p => show AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx _ from
        spqr_do_reserve_pool_fresh_atom_ok env p.1 p.2.1 1 1 gid0 ma0 m0
          p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hpl.rawVec hraw)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p => spqrDoReservePoolGrowSpec γ pl p.1 p.2.1 p.2.2.1 1 1 p.2.2.2.1 gid0 ma0 m0
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
      hExt2 rfl (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [spqrDoReservePoolGrowSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun p rb _ => by dsimp only [spqrDoReservePoolGrowSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun p => show AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx _ from
        spqr_do_reserve_pool_grow_atom_ok env p.1 p.2.1 p.2.2.1 1 1 p.2.2.2.1 gid0 ma0 m0
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 hpl.rawVec hraw)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun loc : Fin 3 =>
        Protocol.DoubleRatchet2i.panicConstAtSpec PANIC_HOOK_STACK
          (match loc with
            | 0 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id
            | 1 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id
            | 2 => pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id)
          abortPre)
      hExt3 rfl (fun _ => Nat.le_refl _)
      (fun loc rb => by
        fin_cases loc <;> (dsimp only [Protocol.DoubleRatchet2i.panicConstAtSpec, aapcs64GprVals]; exact Entails.rfl))
      (fun _ _ _ => Entails.rfl)
      (fun loc => by
        fin_cases loc
        · exact panicConstAddAt_of_loc' hlocs.1 (Nat.le_refl _) hp
        · exact panicConstAddAt_of_loc' hlocs.2.2.1 (Nat.le_refl _) hp
        · exact panicConstAddAt_of_loc' hlocs.2.2.2.1 (Nat.le_refl _) hp)
  let prog := MidProg.add MidProg.empty 26
    { fn := recvKeyPanicL1, cc := 0,
      abPred := FrameChunksAbLayout recvKeyPanicHints.frameSize recvKeyPanicHints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hCalls => by
      have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
        onExit chainRecvKeyAtom pl ctx cliSpqrChainRecvKey_ccTable cliSpqrChainRecvKey_cc
        recvKeyPanicHints recvKeyPanicL1 envCtx maxCS (fun d => stackOf d.sym)
        rfl (fun _ h => h) recvKeyPanic_no_tls hcode hven recvKeyPanic_atom_ok
        (by intro d hd
            simp only [recvKeyPanicHints, cliSpqrChainRecvKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact Nat.le_max_left _ _
            · exact Nat.zero_le _
            · exact Nat.zero_le _)
        (by intro d cCc sig sp hd hLk hSig hCall
            simp only [recvKeyPanicHints, cliSpqrChainRecvKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            have hFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (symAddr d.sym) (V4CallSpec.toCallSpec sig sp) := by
              rw [← hExtSym]
              exact hCalls d.sym d.ccId cCc sig sp hLk
                (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hSig)
                hCall
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, by
                dsimp only [symAddr, recvKeyPanicSymAddr, LinkPlacement.resolveTarget,
                  LinkPlacement.targetBase, panicConstAddSym] at hFn ⊢
                simpa only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
                  show nextKeyInternalAtom.id =
                    Generated.Spqr.rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtomId from rfl,
                  show spqrDoReserveAtom.id =
                    Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId from rfl] using hFn⟩)
        (hSyms := by
            intro d hd
            simp only [recvKeyPanicHints, cliSpqrChainRecvKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rw [hSym, hExtSym]; simp [LinkPlacement.resolveTarget, symAddr, recvKeyPanicSymAddr]))
        (hDataRefs := by
            intro d hd
            simp only [recvKeyPanicHints, cliSpqrChainRecvKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd; rw [hSym, hExtSym]; simp [LinkPlacement.resolveTarget, symAddr, recvKeyPanicSymAddr])
      rw [hExtSym]; exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = sretPtr ∧ x1 = selfPtr ∧ x2 = epoch ∧ x3.truncate 32 = idx ∧
          sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧
          CHAIN_RECV_KEY_POOL_PHYS ≤ pa ∧ CHAIN_RECV_KEY_POOL_SLOTS ≤ sa⌝ ∗
        ChainOwn (MallocngBlock γ) selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap pa sa ∗ abortPre
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 26) (ccId := 0) (nArgs := 4) (nRets := 0)
    (abiSpec := chainRecvKeyPanicPoolSpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx abortPre
      pa sa CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS sn)
    hLinked rfl hstk0 preFn (fun _ _ => ⌜False⌝)
    (fun rb => by dsimp only [chainRecvKeyPanicPoolSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
      dsimp only [preFn]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 = sretPtr ∧ x1 = selfPtr ∧ x2 = epoch ∧
          x3.truncate 32 = idx ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
          (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧
          CHAIN_RECV_KEY_POOL_PHYS ≤ pa ∧ CHAIN_RECV_KEY_POOL_SLOTS ≤ sa⌝ ∗
        (ChainOwn (MallocngBlock γ) selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗
          m.Heap pa sa ∗ abortPre)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hpan, hpa, hsa⟩ => ?_
      subst hx0 hx1 hx2
      obtain ⟨hne0, hparams, epochIndex, targetLink, hepoch_ok, hlink_ok,
        hnext_len, hmod36, hprev_79236, hcases⟩ := recvKey_panic_cases_of_chainOk hok hsmall hpan
      have hmaxOoo : ch.params.maxOooKeysOrDefault = 2000#32 := by rw [hparams]; exact dparams_maxOoo
      have hmaxJump : ch.params.maxJumpOrDefault = 25000#32 := by rw [hparams]; exact dparams_maxJump
      prog_inline
      intro ab _
      have ⟨al0, hal0⟩ : ∃ al, recvKeyPanicL1.allocas = [{ size := 48, align := al }] := ⟨_, rfl⟩
      have hall_eq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep recvKeyPanicL1.allocas ab =
          (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := by
        rw [hal0, midAllocaRes_singleton]; rfl
      conv => lhs; rw [hall_eq]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      prog_enter; prog_steps_block
      rw [hx3_tr]
      let postK : List Val → SepProp := fun rets =>
        |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep recvKeyPanicL1.allocas ab ∗
          matchGprList 0 rets fun _ => ⌜False⌝)
      let blk (bid : BlockId) (args : List Val) : SepProp :=
        wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } fun o _ => onExit o)
          .erased ext { tlsBase := 0#64 } recvKeyPanicL1 ab postK postK (fun o _ => onExit o) bid args
      have hBlk4 :
          (ChainOwn (MallocngBlock γ) x1 .full ch ∗ ptsToUninit x0 32 ∗
            m.Heap pa sa ∗ abortPre ∗ ptsToUninit (ab 0) 48) ⊢
          blk 4 [Val.int .w64 x1, Val.int .w64 x2, Val.int .w64 x0, Val.int .w64 (BitVec.zeroExtend 64 idx)] :=
        recvKeyPanic_blk4 (onExit := onExit) (pl := pl) (γ := γ) F shaInv gid0 ma0 m0
          (paFloor + (pa - CHAIN_RECV_KEY_POOL_PHYS)) (saFloor + (sa - CHAIN_RECV_KEY_POOL_SLOTS))
          x0 x1 x2 ch idx abortPre (m.Heap pa sa) prog ext ab postK epochIndex targetLink
          hExtSym rfl rfl rfl
          (fun o n c next ctr paF saF remP remS =>
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (o, n, c, next, ctr, paF, saF, remP, remS), rfl⟩))))
          (fun s oldP paF saF remP remS =>
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (s, oldP, paF, saF, remP, remS), rfl⟩)))
          (fun s oldP bs oldCap paF saF remP remS =>
            Or.inr (Or.inl ⟨rfl, rfl, (s, oldP, bs, oldCap, paF, saF, remP, remS), rfl⟩))
          (fun loc => Or.inl ⟨rfl, rfl, loc, rfl⟩)
          (by dsimp only [m, mSharedSha_heap]
              exact Entails.trans
                (AtomSep.sepConj_mono_left shaInv (sharedPool_to_deserHeap0 env hpa hsa))
                (by sep_perm))
          hab_bnd hepoch_ok hlink_ok hnext_len hmod36 hprev_79236 hmaxOoo hmaxJump hcases
      by_cases hx2z : x2 = 0#64
      · subst hx2z
        rw [show (0#64 != 0#64) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        have hne_idx32 : (idx != 0#32) = true := bne_iff_ne.mpr fun h0 => by simp [h0] at hne0
        simp only [hne_idx32, ↓reduceIte]
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hBlk4)
      · rw [show (x2 != 0#64) = true from bne_iff_ne.mpr hx2z]
        simp only [↓reduceIte]
        exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_left _ _) hBlk4))
  rw [hExtSym] at hRes; exact hRes

/-- Pooled location-aware `AbiCallOk` panic contract (`12,000,000` B / `1,620` slots) for
`chainRecvKeyAtom` (`Chain::recv_key`) on `mSharedOnce`. -/
theorem chain_recv_key_panic_sharedOnce_ok :
    let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeyPanicPoolSpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx abortPre
        pa sa CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS sn) :=
  abiCallOk_frame_conseq (Spqr.Gf16Accel.SpqrOnceStorageInv pl)
    (chain_recv_key_panic_shared_ok F shaInv env gid0 ma0 m0 paFloor saFloor sretPtr selfPtr ch
      epoch idx abortPre pa sa hs sn hok hsmall hstack hpl hpl_spqr hctx hro_cst32 hro hcode_cat
      hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hhkdf hp)
    (Nat.le_refl _)
    (fun _ => by dsimp only [chainRecvKeyPanicPoolSpec, mSharedOnce_heap, mSharedSha_heap]; sep_perm)
    (fun _ _ => by dsimp only [chainRecvKeyPanicPoolSpec]; exact AtomSep.sepConj_elim_left _ _)

end SharedPanicProof

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool
