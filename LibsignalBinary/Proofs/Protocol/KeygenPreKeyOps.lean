/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import GeneratedLean.RuntimeAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5Keygen02Decomp
import GeneratedLean.VDec.ProtoV5Keygen03Decomp
import GeneratedLean.VDec.ProtoV5Core03Decomp
import GeneratedLean.VDec.ProtoV5Core05Decomp

/-!
# `PreKeyRecord::new` & `PreKeyRecord::public_key` Proofs (`Protocol.KeygenPreKeyOps`)

ProofLib V5 (`v0.92.0`) proofs of `pre_key_record_new_deser_atom_ok` (`ProtoV5Keygen03Decomp`,
`DeserHeap0`) and `pre_key_record_public_key_atom_ok` (`ProtoV5Keygen02Decomp`, zero heap
allocations) together with their symbol wrappers:
1. `PreKeyRecord::public_key`: exposes `PreKeyRecordOwn`'s `pubBytes` slice, calls
   `public_key_deserialize_sym_ok` via `Arm64ExtCallee.ofAbiCallOkSret`, handles the overlapping
   unaligned 32-byte copy in the `.ok` arm via `prog_steps_block` + `Val.encodeLE_decodeLE`, and
   maps the three `CurveError` variants to `SpeRuntimeVal.copy {7, 8, 9}` in the `.error` arms.
2. `PreKeyRecord::new`: derives a slotted (`896`-byte stack) `DeserHeap0` allocator from
   `libc_malloc_impl_slotted_open_ok_at`, proves slotted V5 contracts for `PublicKey::serialize`
   (`ProtoV5Core03Decomp`) and `PrivateKey::serialize` (`ProtoV5Core05Decomp`), steps the
   serialize → alloc → `memcpy` → dealloc pipeline via `abiCallOk_of_midFn_ext_sret_first` +
   `abiCallOk_ite`, and packs `PreKeyRecordOwn`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk Reaches StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim sepExists_mono sepConj_mono sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_frame_r sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (FrameChunksAbLayout)
open ProofLib.Arm64.V5 (Arm64ExtCallee aapcs64GprVals matchGprList abiCallOk_of_midFn_ext abiCallOk_of_midFn_ext_sret_first)
open GeneratedLean.VDec.ProtoV5Keygen02Decomp (protoKeygen02_hints protoKeygen02_l2 protoKeygen02_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Keygen03Decomp (protoKeygen03_hints protoKeygen03_l2 protoKeygen03_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Core03Decomp (protoCore03_hints protoCore03_l2 protoCore03_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5Core05Decomp (protoCore05_hints protoCore05_l2 protoCore05_lowerSoundWith)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement MallocngDepsIfaceAt MallocngBlock MallocngHeapPAt MallocngCodeRodataCtx
  mkMallocngIfaceGib2 maxHeapPhysInit maxMallocReqAt maxMallocReqAt_gib2
  metaShiftGuardAt metaShiftGuardAt_gib2 mallocAtom
  mallocOpenPoolStepSpecAt mallocImplSlottedOpenSpecAt mallocImplSlottedOpenIdSpecAt
  mmapOpenHeapSepAt allocMetaStateSepAt mmapOpenHeapSepAt_to_heapPAt
  malloc_wrap_sym_ok libc_malloc_impl_slotted_open_ok_at freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD MallocngStateInv GroupDesc mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSym rustDeallocSym rustNoAllocShimSpec rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair SignalProtocolError djbType)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeCopyTag SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn ResultNeg2Own
  RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn CurvePubKeyResultOwn
  publicKeyDeserializeSym publicKeyDeserializeSpec public_key_deserialize_sym_ok
  publicKeySerializeSym privateKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred deserPoolPred_pe_se_floor deserPoolPred_alloc_slotted)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserPoolHeap DeserHeap0 deserHeap0_mono mkDeserPoolIface
  mkDeserPoolIface_ctx mkDeserPoolIface_heap mkDeserPoolIface_block mkDeserPoolIface_freeStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (mallocCost_le_floor_add_pool)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordNewSym preKeyRecordPublicKeySym preKeyRecordNewAtom preKeyRecordPublicKeyAtom
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  PREKEY_NEW_POOL_PHYS PREKEY_NEW_POOL_SLOTS6400
  preKeyRecordNewDeserSpec preKeyRecordPublicKeySpec
)

/-! ## 1. Shared Low-Level Byte, Slice, & `PreKeyRecord` Helpers -/

private def handleErrorSym : String := "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
private def rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"

private theorem bv64_beq_zero_false {x : BitVec 64} (h : x ≠ 0#64) : (x == 0#64) = false := by
  cases hb : (x == 0#64) with
  | false => rfl
  | true => exact absurd (LawfulBEq.eq_of_beq hb) h

private theorem entails_bupd_step {P A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (hPull : P ⊢ A ∗ R) (hStep : A ⊢ |==> B) (hCont : B ∗ R ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hPull (Entails.trans (sepConj_mono hStep Entails.rfl)
    (Entails.trans (bupd_frame_r B R) (Entails.trans (AtomSep.bupd_mono hCont) ?_)))
  exact AtomSep.IPM.ElimBupd.elim_bupd (L := AtomSep.IPM.instIpmLogicAtomSep) (Q := Q)

private theorem abiCallOk_false {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] :
    AbiCallOk onExit addr ctx { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => emp } := by
  apply AbiCallOk.of_exact_stack; intro _ _
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

private theorem abiCallOk_ite {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] (p : AtomSep.MachineRegs → Prop) [DecidablePred p]
    {s1 s2 : AbiSpec} (h1 : AbiCallOk onExit addr ctx s1) (h2 : AbiCallOk onExit addr ctx s2) :
    AbiCallOk onExit addr ctx
      { stackNeed := Nat.max s1.stackNeed s2.stackNeed
        pre := fun rb => if p rb then s1.pre rb else s2.pre rb
        post := fun rb rb' => if p rb then s1.post rb rb' else s2.post rb rb' } := by
  rw [AbiCallOk.def_iff] at h1 h2 ⊢; intro rb cap hsp hcap
  by_cases hp : p rb
  · simpa only [hp, ↓reduceIte] using h1 rb cap hsp (Nat.le_trans (Nat.le_max_left _ _) hcap)
  · simpa only [hp, ↓reduceIte] using h2 rb cap hsp (Nat.le_trans (Nat.le_max_right _ _) hcap)

private def VecU8TailOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
  (if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)

private theorem rustVecU8_expose (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr =>
    pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ =>
      pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, by omega, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc; obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem rustVecU8_repack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs) ⊢
      RustVecU8Own block hdrPtr dq bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  by_cases hc : cap = 0
  · subst hc; obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem preKeyRecordOwn_intro (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (preKeyId : BitVec 32) (recPad : List (BitVec 8))
    (hrec56 : recPtr.toNat + 56 ≤ 2 ^ 64) (hrecPad : recPad.length = 4) :
    (RustVecU8Own block recPtr dqRec pubBs ∗ RustVecU8Own block (recPtr + 24#64) dqRec privBs ∗
     ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗ ptsTo (recPtr + 52#64) dqRec recPad) ⊢
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad); exact pure_sepConj_intro_left ⟨hrec56, hrecPad⟩ Entails.rfl

private theorem spe_copy_err_intro {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {w1 w2 : BitVec 64} {mid32 : List (BitVec 8)}
    (tag : Nat) {err : SignalProtocolError} (hptr : ptr.toNat + 48 ≤ 2 ^ 64)
    (hw1 : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (htag : isSpeCopyTag tag = true)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne : tag ≠ 23) (hmid : mid32.length = 32) :
    (ptsTo ptr .full (leBytes64 w1) ∗ ptsTo (ptr + 8#64) .full (leBytes64 w2) ∗
      ptsTo (ptr + 16#64) .full mid32) ⊢ SignalProtocolErrorOwn block ptr .full err := by
  subst hw1; dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]
  refine pure_sepConj_intro_left ⟨hptr, htag, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [hmid]), show (leBytes64 w2).length = 8 from rfl, BitVec.add_assoc]
  sep_cancel

private theorem publicKeyDeserialize_cases (bs : List (BitVec 8)) :
    (∃ pk, PublicKey.deserialize bs = .ok pk) ∨ PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
      (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
      (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) := by
  unfold PublicKey.deserialize; cases bs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; by_cases h32 : 32 ≤ rest.length
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, h32, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))

/-! ## 2. `PreKeyRecord::new` (ProofLib V5, `DeserHeap0`) -/

private theorem uninit_33_v5 {p : BitVec 64} :
    ptsToUninit p 33 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl

private theorem uninit_32_v5 {p : BitVec 64} :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)

private theorem uninit_24_v5 {p : BitVec 64} :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc]; rfl

private theorem uninit_56_new_v5 {p : BitVec 64} :
    ptsToUninit p 56 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
      ptsToUninit (p + 48#64) 4 ∗ ptsToUninit (p + 52#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem rustVecU8_full_intro (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen_ne : bs.length ≠ 0) (hlen63 : bs.length < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢ RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ bs.length); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen_ne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hbuf_ne, hbuf_bnd⟩ ?_; sep_frame

private theorem malloc_deserHeap0_slotted_req_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hr_lt : req < MMAP_THRESHOLD) (hp_rem : poolAllocPhys req ≤ remPhys)
    (hs_rem : poolAllocSlots6400 req ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = req)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req))
        (MallocngBlock γ) 896) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl := Entails.trans hm (by
    change MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte ⊢ _; unfold MallocngCodeRodataCtx; sep_frame)
  refine malloc_wrap_sym_ok hplM hcode_wrap ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [mallocOpenPoolStepSpecAt]
  refine Reaches.assert_pure (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt .gib2 ∧ rb0.x0.toNat = req)
    (by sep_frame) fun ⟨hreq1, _, hreq_eq⟩ => ?_
  conv => lhs; unfold DeserHeap0 DeserPoolHeap MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := MallocngStateInv st ∧ 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + 0 + pe ≤ maxHeapPhysInit .gib2 ∧
      DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400) st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have hlt : rb0.x0.toNat < MMAP_THRESHOLD := hreq_eq ▸ hr_lt
  obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
  obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool hreq1
  have hopen := libc_malloc_impl_slotted_open_ok_at (vg := .gib2) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm st retiredIds pe se 896 false (by decide)
    rb0 896 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt; simp only [Nat.zero_add]
    have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < MMAP_THRESHOLD ∧ MallocngStateInv st ∧
        mallocPhysCost rb0.x0.toNat ≤ pe ∧ mallocSlotsCost rb0.x0.toNat ≤ se ∧
        4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit .gib2 ∧
        metaShiftGuardAt .gib2 st 25 :=
      ⟨hreq1, hlt, hinv, by subst hreq_eq; omega, by subst hreq_eq; omega, by omega, by simp only [metaShiftGuardAt_gib2]⟩
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocImplSlottedOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem =>
      pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
    have hQ'' : DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + (remPhys - poolAllocPhys req))
        (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 req)) st'' 0 physRem 0 slotsRem := by
      subst hreq_eq
      have h1 := deserPoolPred_alloc_slotted hreq1 hlt
        (show poolAllocPhys rb0.x0.toNat ≤ paFloor + remPhys by omega)
        (show poolAllocSlots6400 rb0.x0.toNat ≤ 6400 * saFloor + remSlots6400 by omega)
        hinv (by simpa [DeserPoolBPred] using hP) hstep
      simpa [DeserPoolBPred,
        show paFloor + remPhys - poolAllocPhys rb0.x0.toNat = paFloor + (remPhys - poolAllocPhys rb0.x0.toNat) by omega,
        show 6400 * saFloor + remSlots6400 - poolAllocSlots6400 rb0.x0.toNat =
          6400 * saFloor + (remSlots6400 - poolAllocSlots6400 rb0.x0.toNat) by omega] using h1
    have hfold : mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req) := by
      simpa only [DeserHeap0, DeserPoolHeap, Nat.zero_add] using
        mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
          hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ''
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ (sepConj_mono_right _ (sepConj_mono_right _ hfold))

private abbrev rdlAllocPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) (sz al : BitVec 64) : SepProp :=
  ⌜sz.toNat = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ al.toNat ≤ 16 ∧ al.toNat ≤ req ∧
    poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private abbrev rdlAllocPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) (p : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64⌝ ∗
  ptsToUninit p req ∗ MallocngBlock γ p req ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)

private def rdlAllocDeserSlottedSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 896
  pre := fun rb => rdlAllocPre γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 rb.x0 rb.x1
  post := fun _ rb' => rdlAllocPost γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 rb'.x0

private theorem rust_alloc_deserHeap0_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocDeserSlottedSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_rdl_alloc
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocDeserSlottedSpec, rdlAllocPre, rdlAllocPost]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 896 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm) (Reaches.pure_left fun ⟨hreq, h1, hlt, hal16, halReq, hpa, hsa⟩ => ?_)
  subst hreq
  sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hmax_gib2 : rb.x0.toNat ≤ maxMallocReqAt .gib2 := by
        rw [maxMallocReqAt_gib2]; unfold MMAP_THRESHOLD at hlt; omega
      have hmalloc := malloc_deserHeap0_slotted_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hm gid0 ma0 m0 paFloor saFloor rb.x0.toNat remPhys remSlots6400 hlt hpa hsa
      sym_call hmalloc

private abbrev pubKeySerPre (γ : GName) (pl : LinkPlacement) (pkPtr : BitVec 64) (dqPk : Dfrac)
    (pk : PublicKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (x0 : BitVec 64) : SepProp :=
  ⌜x0 = pkPtr ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
  PublicKeyAt pkPtr dqPk pk ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private abbrev pubKeySerPost (γ : GName) (pl : LinkPlacement) (pkPtr : BitVec 64) (dqPk : Dfrac)
    (pk : PublicKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (r0 r1 : BitVec 64) : SepProp :=
  PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn (MallocngBlock γ) r0 r1 pk.serialize ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)

private def pubKeySerDeserSlottedSpec (γ : GName) (pl : LinkPlacement) (pkPtr : BitVec 64) (dqPk : Dfrac)
    (pk : PublicKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 896
  pre := fun rb => pubKeySerPre γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rb.x0
  post := fun _ rb' => pubKeySerPost γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rb'.x0 rb'.x1

private theorem public_key_serialize_deser_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (pubKeySerDeserSlottedSpec γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplP.no_veneers _))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
  refine abiCallOk_of_midFn_ext 99 0 1 2 protoCore03_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr rustNoAllocShimSym) (fun _ => emp) (fun _ _ => emp)
      (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl) hshim,
     Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr rustAllocSym)
      (fun xs => match xs with | [sz, al] => rdlAllocPre γ pl gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400 sz al | _ => ⌜False⌝)
      (fun _ rs => match rs with | [p] => rdlAllocPost γ pl gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400 p | _ => emp)
      (fun _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl) halloc,
     Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr handleErrorSym) (fun _ => ⌜False⌝) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) abiCallOk_false] (32 + 896)
    (fun xs => match xs with
      | [x0] => pubKeySerPre γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 x0
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] => pubKeySerPost γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 r0 r1
      | _ => emp)
    (fun _ => by dsimp only [pubKeySerDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [pubKeySerDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      protoCore03_lowerSoundWith onExit pl ctx envCtx 896
        (fun d => Arm64ExtCallee.stackOf 99 (32 + 896) _ d.sym) hcode hven
        (fun d hd => by
          simp only [protoCore03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocDeserSlottedSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun d hd => by
          simp only [protoCore03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSym, rustAllocSym, handleErrorSym]⟩)))
    (fun xs hLen => ?_) (hStack := by dsimp only [pubKeySerDeserSlottedSpec]; decide)
  rcases xs with _ | ⟨x0, _ | _⟩
  · simp at hLen
  · ipm enter as [hCtx, [pure hPre, [hPk, hHeap]]]; rcases hPre with ⟨rfl, hphys, hslots⟩; ipm exit
    prog_inline; intro ab _
    prog_steps_block; prog_ext_call! => _; prog_steps_block; prog_ext_call! => buf
    ipm enter as [hRet, hFrame]
    ipm have [pure hBufP, [hBufU, [hBlk, hHeap']]] from hyp hRet
    rcases hBufP with ⟨hbuf_ne, _, _, hbuf_bnd⟩; ipm exit
    prog_steps_block
    rw [bv64_beq_zero_false hbuf_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [PublicKeyAt]; simp only [uninit_33_v5]
    prog_steps
    rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [hpk_len, ProofLib.V4.MemW.bytes]),
        ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [hpk_len, ProofLib.V4.MemW.bytes])]
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, matchGprList, pubKeySerPost,
      BoxSliceRegsOwn, PublicKeyAt]
    simp only [↓reduceDIte, hser_len, show ¬(33 = 0) by decide, ↓reduceIte, List.drop_zero,
      show (pk.bytes.toList.drop 16).take 16 = pk.bytes.toList.drop 16 by simp [List.take_of_length_le, hpk_len]]
    have hjoin_ser : (ptsTo buf .full [5#8] ∗ ptsTo (buf + 1#64) .full (pk.bytes.toList.take 16) ∗
        ptsTo (buf + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo buf .full pk.serialize := by
      have l1 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
      have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := by
        simp [PublicKey.serialize, djbType, List.take_append_drop]
      rw [hser, ptsTo_append (by simp [hpk_len] at hbuf_bnd ⊢), List.length_singleton,
          ptsTo_append (by simp [hpk_len] at hbuf_bnd ⊢), l1]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hjoin_ser]; sep_cancel
    exact ⟨by decide, hbuf_ne, by omega, trivial⟩
  · simp at hLen

private abbrev privKeySerPre (γ : GName) (pl : LinkPlacement) (skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : PrivateKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (sr x0 : BitVec 64) : SepProp :=
  ⌜x0 = skPtr ∧ sr.toNat + 24 ≤ 2 ^ 64 ∧ poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400⌝ ∗
  ptsToUninit sr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private abbrev privKeySerPost (γ : GName) (pl : LinkPlacement) (skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : PrivateKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (sr : BitVec 64) : SepProp :=
  PrivateKeyAt skPtr dqSk sk ∗
  (∃ₛ privBuf : BitVec 64, ⌜privBuf ≠ 0#64 ∧ privBuf.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sr .full 32#64 ∗ ptsToU64 (sr + 8#64) .full privBuf ∗ ptsToU64 (sr + 16#64) .full 32#64 ∗
    ptsTo privBuf .full sk.bytes.toList ∗ MallocngBlock γ privBuf 32) ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 32) (remSlots6400 - poolAllocSlots6400 32)

private def privKeySerDeserSlottedAnySpec (γ : GName) (pl : LinkPlacement) (skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : PrivateKey) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 896
  pre := fun rb => privKeySerPre γ pl skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rb.x8 rb.x0
  post := fun rb _ => privKeySerPost γ pl skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rb.x8

private theorem private_key_serialize_deser_slotted_any_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privKeySerDeserSlottedAnySpec γ pl skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplP.no_veneers _))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  refine abiCallOk_of_midFn_ext_sret_first 99 0 1 protoCore05_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr rustNoAllocShimSym) (fun _ => emp) (fun _ _ => emp)
      (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl) hshim,
     Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr rustAllocSym)
      (fun xs => match xs with | [sz, al] => rdlAllocPre γ pl gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400 sz al | _ => ⌜False⌝)
      (fun _ rs => match rs with | [p] => rdlAllocPost γ pl gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400 p | _ => emp)
      (fun _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl) halloc,
     Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr handleErrorSym) (fun _ => ⌜False⌝) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) abiCallOk_false] (32 + 896)
    (fun sr xs => match xs with
      | [x0] => privKeySerPre γ pl skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 sr x0
      | _ => ⌜False⌝)
    (fun sr _ => privKeySerPost γ pl skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 sr)
    (fun _ => by dsimp only [privKeySerDeserSlottedAnySpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [privKeySerDeserSlottedAnySpec, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      protoCore05_lowerSoundWith onExit pl ctx envCtx 896
        (fun d => Arm64ExtCallee.stackOf 99 (32 + 896) _ d.sym) hcode hven
        (fun d hd => by
          simp only [protoCore05_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocDeserSlottedSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun d hd => by
          simp only [protoCore05_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              rustNoAllocShimSym, rustAllocSym, handleErrorSym]⟩)))
    (fun sr xs hLen => ?_) (hStack := by dsimp only [privKeySerDeserSlottedAnySpec]; decide)
  rcases xs with _ | ⟨x0, _ | _⟩
  · simp at hLen
  · ipm enter as [hCtx, [pure hPre, [hSr, [hSk, hHeap]]]]; rcases hPre with ⟨rfl, hsret24, hphys, hslots⟩; ipm exit
    prog_inline; intro ab _
    prog_steps_block; prog_ext_call! => _; prog_steps_block; prog_ext_call! => buf
    ipm enter as [hRet, hFrame]
    ipm have [pure hBufP, [hBufU, [hBlk, hHeap']]] from hyp hRet
    rcases hBufP with ⟨hbuf_ne, _, _, hbuf_bnd⟩; ipm exit
    prog_steps_block
    rw [bv64_beq_zero_false hbuf_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [PrivateKeyAt]; simp only [uninit_24_v5, uninit_32_v5]
    prog_steps
    rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [hsk_len, ProofLib.V4.MemW.bytes]),
        ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [hsk_len, ProofLib.V4.MemW.bytes])]
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, matchGprList, privKeySerPost,
      ptsToU64, PrivateKeyAt]
    simp only [List.drop_zero, show (sk.bytes.toList.drop 16).take 16 = sk.bytes.toList.drop 16 by
      simp [List.take_of_length_le, hsk_len]]
    have hjoin_sk : (ptsTo buf .full (sk.bytes.toList.take 16) ∗
        ptsTo (buf + 16#64) .full (sk.bytes.toList.drop 16)) = ptsTo buf .full sk.bytes.toList := by
      have l1 : (sk.bytes.toList.take 16).length = 16 := by simp [hsk_len]
      conv => rhs; rw [(List.take_append_drop 16 sk.bytes.toList).symm]
      rw [ptsTo_append (by simp [hsk_len] at hbuf_bnd ⊢), l1]
    sep_rw [Entails.of_eq hjoin_sk]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨hbuf_ne, hbuf_bnd⟩ ?_; sep_cancel
  · simp at hLen

private def freeDeserSlottedAnySpec (γ : GName) (pl : LinkPlacement)
    (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb => ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ MallocngBlock γ rb.x0 req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private theorem rust_dealloc_deserHeap0_slotted_any_of_iface
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (mD : MallocngIface onExit pl) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hmD : ctx ⊢ mD.Ctx)
    (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hHeap : mD.Heap = DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (hBlock : mD.Block = MallocngBlock γ)
    (hFreeStk : mD.freeStackNeed = 1680)
    (href0 : freePhysRefund req = 0) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeDeserSlottedAnySpec γ pl req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have h := (AbiCallOk.def_iff.mp
    (rust_dealloc_block_in_runtime_ctx (onExit := onExit) mD rb.x0 req 0 0 hplR hrt hmD))
    rb cap hsp (hFreeStk ▸ hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h)
  · dsimp only [freeDeserSlottedAnySpec, freeBlockBudgetSpec, DeserHeap0]
    rw [hHeap, hBlock]; sep_frame
  · intro _; dsimp only [freeDeserSlottedAnySpec, freeBlockBudgetSpec, DeserHeap0]
    rw [hHeap, href0, Nat.add_zero]; exact Entails.rfl

private theorem rust_dealloc_deserHeap0_slotted_any_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (href0 : freePhysRefund req = 0) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeDeserSlottedAnySpec γ pl req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  rust_dealloc_deserHeap0_slotted_any_of_iface
    (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    γ hplR hrt
    ((mkDeserPoolIface_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400).symm ▸ hm)
    req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    (mkDeserPoolIface_heap hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_block hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    (mkDeserPoolIface_freeStackNeed hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400)
    href0

/-- Pooled `PreKeyRecord::new` atom contract on `DeserHeap0` (`C05`). -/
theorem pre_key_record_new_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr kpPtr : BitVec 64) (dqKp : Dfrac) (preKeyId : BitVec 32) (kp : KeyPair)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordNewAtom.id) ctx
      (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp preKeyId kp
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordNewAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded preKeyRecordNewAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  have ⟨hp33, hs33, hp32, hs32⟩ : poolAllocPhys 33 = 384 ∧ poolAllocSlots6400 33 = 375 ∧
      poolAllocPhys 32 = 384 ∧ poolAllocSlots6400 32 = 375 := by decide
  have hpk_ser_len : kp.publicKey.serialize.length = 33 := by simp [PublicKey.serialize, kp.publicKey.bytes.toList_length]
  have hsk_len : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.toList_length
  let rp1 := remPhys - poolAllocPhys 33
  let rs1 := remSlots6400 - poolAllocSlots6400 33
  let rp2 := rp1 - poolAllocPhys 33
  let rs2 := rs1 - poolAllocSlots6400 33
  let rp3 := rp2 - poolAllocPhys 32
  let rs3 := rs2 - poolAllocSlots6400 32
  let rp4 := rp3 - poolAllocPhys 32
  let rs4 := rs3 - poolAllocSlots6400 32
  have hpubSer := public_key_serialize_deser_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hcore hrt hm kpPtr dqKp kp.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hallocBoth := abiCallOk_ite (fun rb => rb.x0 = 33#64)
    (rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 rp1 rs1)
    (rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 rp3 rs3)
  have hcpyBoth := abiCallOk_ite (fun rb => rb.x2 = 33#64)
    (memcpy_in_rt (onExit := onExit) .full kp.publicKey.serialize hplP hrt)
    (memcpy_in_rt (onExit := onExit) .full kp.privateKey.bytes.toList hplP hrt)
  have hdeallocBoth := abiCallOk_ite (fun rb => rb.x1 = 33#64)
    (rust_dealloc_deserHeap0_slotted_any_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm 33 gid0 ma0 m0 paFloor saFloor rp2 rs2 (by decide))
    (rust_dealloc_deserHeap0_slotted_any_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm 32 gid0 ma0 m0 paFloor saFloor rp4 rs4 (by decide))
  have hprivSer := private_key_serialize_deser_slotted_any_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hcore hrt hm (kpPtr + 32#64) dqKp kp.privateKey gid0 ma0 m0 paFloor saFloor rp2 rs2
  refine abiCallOk_of_midFn_ext_sret_first 99 0 2 protoKeygen03_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 1 2 (pl.symAddr publicKeySerializeSym)
      (fun xs => match xs with | [x0] => pubKeySerPre γ pl kpPtr dqKp kp.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 x0 | _ => ⌜False⌝)
      (fun _ rs => match rs with | [r0, r1] => pubKeySerPost γ pl kpPtr dqKp kp.publicKey gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 r0 r1 | _ => emp)
      (fun _ => by dsimp only [pubKeySerDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [pubKeySerDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl) hpubSer,
     Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr handleErrorSym) (fun _ => ⌜False⌝) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) abiCallOk_false,
     Arm64ExtCallee.ofAbiCallOk 2 3 0 0 (pl.symAddr rustNoAllocShimSym) (fun _ => emp) (fun _ _ => emp)
      (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl) hshim,
     Arm64ExtCallee.ofAbiCallOk 3 4 2 1 (pl.symAddr rustAllocSym)
      (fun xs => match xs with
        | [sz, al] => if sz = 33#64 then rdlAllocPre γ pl gid0 ma0 m0 paFloor saFloor 33 rp1 rs1 sz al
                      else rdlAllocPre γ pl gid0 ma0 m0 paFloor saFloor 32 rp3 rs3 sz al
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [sz, _], [p] => if sz = 33#64 then rdlAllocPost γ pl gid0 ma0 m0 paFloor saFloor 33 rp1 rs1 p
                          else rdlAllocPost γ pl gid0 ma0 m0 paFloor saFloor 32 rp3 rs3 p
        | _, _ => emp)
      (fun _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [rdlAllocDeserSlottedSpec, aapcs64GprVals]; exact Entails.rfl) hallocBoth,
     Arm64ExtCallee.ofAbiCallOk 4 5 3 1 (pl.symAddr "memcpy")
      (fun xs => match xs with
        | [dst, src, len] =>
          if len = 33#64 then ⌜len.toNat = 33 ∧ dst.toNat + 33 ≤ 2 ^ 64 ∧ src.toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 33 ∗ ptsTo src .full kp.publicKey.serialize
          else ⌜len.toNat = 32 ∧ dst.toNat + 32 ≤ 2 ^ 64 ∧ src.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 32 ∗ ptsTo src .full kp.privateKey.bytes.toList
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [dst, src, len], [r0] =>
          if len = 33#64 then ptsTo dst .full kp.publicKey.serialize ∗ ptsTo src .full kp.publicKey.serialize ∗ ⌜r0 = dst⌝
          else ptsTo dst .full kp.privateKey.bytes.toList ∗ ptsTo src .full kp.privateKey.bytes.toList ∗ ⌜r0 = dst⌝
        | _, _ => emp)
      (fun rb => by
        dsimp [memcpyUninitSpec, aapcs64GprVals]
        by_cases h : rb.x2 = 33#64 <;>
          (simp only [h, ↓reduceIte]; refine pure_sepConj_elim_left (fun ⟨h1, h2, h3⟩ => ?_); rw [h1])
        · exact pure_sepConj_intro_left ⟨hpk_ser_len, h2, h3⟩ Entails.rfl
        · exact pure_sepConj_intro_left ⟨hsk_len, h2, h3⟩ Entails.rfl)
      (fun _ _ => by dsimp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl) hcpyBoth,
     Arm64ExtCallee.ofAbiCallOk 5 6 3 0 (pl.symAddr rustDeallocSym)
      (fun xs => match xs with
        | [ptr, sz, _] =>
          if sz = 33#64 then ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr 33 ∗ MallocngBlock γ ptr 33 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
          else ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr 32 ∗ MallocngBlock γ ptr 32 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [_, sz, _] =>
          if sz = 33#64 then emp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
          else emp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4
        | _ => emp)
      (fun _ => by dsimp only [freeDeserSlottedAnySpec, aapcs64GprVals]; exact Entails.rfl)
      (fun rb _ => by
        dsimp [freeDeserSlottedAnySpec, aapcs64GprVals]
        by_cases h : rb.x1 = 33#64 <;> simp only [h, ↓reduceIte] <;> sep_perm) hdeallocBoth,
     Arm64ExtCallee.ofAbiCallOkSret 6 7 1 (pl.symAddr privateKeySerializeSym)
      (fun sr xs => match xs with | [x0] => privKeySerPre γ pl (kpPtr + 32#64) dqKp kp.privateKey gid0 ma0 m0 paFloor saFloor rp2 rs2 sr x0 | _ => ⌜False⌝)
      (fun sr _ => privKeySerPost γ pl (kpPtr + 32#64) dqKp kp.privateKey gid0 ma0 m0 paFloor saFloor rp2 rs2 sr)
      (fun _ => by dsimp only [privKeySerDeserSlottedAnySpec, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [privKeySerDeserSlottedAnySpec, aapcs64GprVals]; exact Entails.rfl) hprivSer]
    (112 + 1680)
    (fun sr xs => match xs with
      | [x0, x1] =>
        ⌜sr = sretPtr ∧ x0.truncate 32 = preKeyId ∧ x1 = kpPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
          PREKEY_NEW_POOL_PHYS ≤ remPhys ∧ PREKEY_NEW_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 56 ∗ KeyPairAt kpPtr dqKp kp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ => PreKeyRecordOwn (MallocngBlock γ) sretPtr .full kp.publicKey.serialize kp.privateKey.bytes.toList preKeyId ∗
      KeyPairAt kpPtr dqKp kp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - PREKEY_NEW_POOL_PHYS) (remSlots6400 - PREKEY_NEW_POOL_SLOTS6400))
    (fun _ => by dsimp only [preKeyRecordNewDeserSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [preKeyRecordNewDeserSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      protoKeygen03_lowerSoundWith onExit pl ctx envCtx 1680
        (fun d => Arm64ExtCallee.stackOf 99 (112 + 1680) _ d.sym) hcode hven
        (fun d hd => by
          simp only [protoKeygen03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
              pubKeySerDeserSlottedSpec, rustNoAllocShimSpec, rdlAllocDeserSlottedSpec,
              memcpyUninitSpec, freeDeserSlottedAnySpec, privKeySerDeserSlottedAnySpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun d hd => by
          simp only [protoKeygen03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              Arm64ExtCallee.ofAbiCallOkSret, publicKeySerializeSym, handleErrorSym,
              rustNoAllocShimSym, rustAllocSym, rustDeallocSym, privateKeySerializeSym]⟩)))
    (fun sr xs hLen => ?_) (hStack := by dsimp only [preKeyRecordNewDeserSpec]; decide)
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
  · simp at hLen
  · simp at hLen
  · ipm enter as [hCtx, [pure hPre, [hSr, [hKp, hHeap]]]]
    rcases hPre with ⟨rfl, hwid, rfl, hsret56, hremP, hremS⟩
    have hpp_ge : PREKEY_NEW_POOL_PHYS = 2048 := rfl
    have hps_ge : PREKEY_NEW_POOL_SLOTS6400 = 2048 := rfl
    have hKpUnf : KeyPairAt x1 dqKp kp ⊢
        ⌜x1.toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt x1 dqKp kp.publicKey ∗
        PrivateKeyAt (x1 + 32#64) dqKp kp.privateKey := by unfold KeyPairAt; exact Entails.rfl
    ipm have [pure hkp64, [hPubAt, hPrivAt]] consuming hKp by hKpUnf; ipm exit
    prog_inline; intro ab _
    prog_alloca_split (ab 0) into [8, 24]
    ipm enter as [hOuter, [pure hab0, [hA0, _]]]; ipm exit
    prog_steps_block
    prog_ext_call! => (pubTmp, pubLen)
    · exact ⟨rfl, by omega, by omega⟩
    conv => lhs; dsimp only [BoxSliceRegsOwn]; simp only [hpk_ser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    ipm enter as [hPubRet, hFrame]
    ipm have [hPubAt', [[pure hPubP, [hPubTmpMem, hPubTmpBlk]], hHeap1]] from hyp hPubRet
    rcases hPubP with ⟨_, hpubTmp_ne, hpubTmp_bnd, rfl⟩; ipm exit
    prog_steps; prog_ext_call! => _; prog_steps
    prog_ext_call! => pubBuf
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by dsimp [rp1]; omega, by dsimp [rs1]; omega⟩
    ipm enter as [hAlloc1, hFrame]
    ipm have [pure hPubBufP, [hPubBufU, [hPubBufBlk, hHeap2]]] from hyp hAlloc1
    rcases hPubBufP with ⟨hpubBuf_ne, _, _, hpubBuf_bnd⟩; ipm exit
    prog_steps; rw [bv64_beq_zero_false hpubBuf_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps; prog_ext_call! => _mc1; prog_steps
    have hdemPub : ptsTo pubTmp .full kp.publicKey.serialize ⊢ |==> ptsToUninit pubTmp 33 := by
      simpa only [hpk_ser_len] using ptsTo_uninit_of_full pubTmp kp.publicKey.serialize
    refine entails_bupd_step (by sep_cancel; exact Entails.rfl) hdemPub ?_
    prog_ext_call! => _; prog_steps
    prog_ext_call! => _
    · exact ⟨rfl, by bv_omega, by dsimp [rp2, rp1]; omega, by dsimp [rs2, rs1]; omega⟩
    ipm enter as [hPrivRet, hFrame]
    ipm have [hPrivAt', [⟨privTmp, [pure hPrivTmpP, [hS0, [hS8, [hS16, [hPrivTmpMem, hPrivTmpBlk]]]]]⟩, hHeap3]]
      from hyp hPrivRet
    rcases hPrivTmpP with ⟨hprivTmp_ne, hprivTmp_bnd⟩; ipm exit
    conv => lhs; simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]
    prog_steps; prog_ext_call! => _; prog_steps
    prog_ext_call! => privBuf
    · exact ⟨by decide, by decide, by decide, by decide, by decide,
        by dsimp [rp3, rp2, rp1]; omega, by dsimp [rs3, rs2, rs1]; omega⟩
    ipm enter as [hAlloc2, hFrame]
    ipm have [pure hPrivBufP, [hPrivBufU, [hPrivBufBlk, hHeap4]]] from hyp hAlloc2
    rcases hPrivBufP with ⟨hprivBuf_ne, _, _, hprivBuf_bnd⟩; ipm exit
    prog_steps; rw [bv64_beq_zero_false hprivBuf_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps; prog_ext_call! => _mc2
    conv => lhs; simp only [uninit_56_new_v5]
    prog_pure; prog_materialize (sr + 52#64); intro recPad hrecPad
    prog_steps
    have hdemPriv : ptsTo privTmp .full kp.privateKey.bytes.toList ⊢ |==> ptsToUninit privTmp 32 := by
      simpa only [hsk_len] using ptsTo_uninit_of_full privTmp kp.privateKey.bytes.toList
    refine entails_bupd_step (by sep_cancel; exact Entails.rfl) hdemPriv ?_
    prog_ext_call! => _; prog_steps; prog_reclaim
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64, matchGprList]
    simp only [↓reduceDIte, hwid]
    have hpub_vec : (ptsTo sr .full (leBytes64 33#64) ∗ ptsTo (sr + 8#64) .full (leBytes64 pubBuf) ∗
        ptsTo (sr + 16#64) .full (leBytes64 33#64) ∗ ptsTo pubBuf .full kp.publicKey.serialize ∗
        MallocngBlock γ pubBuf 33) ⊢ RustVecU8Own (MallocngBlock γ) sr .full kp.publicKey.serialize := by
      simpa only [ptsToU64, hpk_ser_len] using rustVecU8_full_intro (MallocngBlock γ) sr pubBuf
        kp.publicKey.serialize (by omega) (by omega) (by omega) hpubBuf_ne (by rw [hpk_ser_len]; omega)
    have hpriv_vec : (ptsTo (sr + 24#64) .full (leBytes64 32#64) ∗ ptsTo (sr + 32#64) .full (leBytes64 privBuf) ∗
        ptsTo (sr + 40#64) .full (leBytes64 32#64) ∗ ptsTo privBuf .full kp.privateKey.bytes.toList ∗
        MallocngBlock γ privBuf 32) ⊢ RustVecU8Own (MallocngBlock γ) (sr + 24#64) .full kp.privateKey.bytes.toList := by
      simpa only [ptsToU64, hsk_len, BitVec.add_assoc, show (24#64 : BitVec 64) + 8#64 = 32#64 by decide,
        show (24#64 : BitVec 64) + 16#64 = 40#64 by decide] using
        rustVecU8_full_intro (MallocngBlock γ) (sr + 24#64) privBuf kp.privateKey.bytes.toList
          (by bv_omega) (by omega) (by omega) hprivBuf_ne (by rw [hsk_len]; omega)
    have h32_eq : ptsTo (sr + 48#64) .full (Arm64.leBytes32 preKeyId) = ptsToU32 (sr + 48#64) .full preKeyId := rfl
    have hkp_repack : (PublicKeyAt x1 dqKp kp.publicKey ∗ PrivateKeyAt (x1 + 32#64) dqKp kp.privateKey) ⊢
        KeyPairAt x1 dqKp kp := by unfold KeyPairAt; exact pure_sepConj_intro_left hkp64 Entails.rfl
    have hheap_mono : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4 ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - PREKEY_NEW_POOL_PHYS) (remSlots6400 - PREKEY_NEW_POOL_SLOTS6400) :=
      deserHeap0_mono γ pl (by dsimp [rp4, rp3, rp2, rp1]; omega) (by dsimp [rs4, rs3, rs2, rs1]; omega)
    sep_rw [hpub_vec]; sep_rw [hpriv_vec]; sep_rw [Entails.of_eq h32_eq]
    sep_rw [preKeyRecordOwn_intro (MallocngBlock γ) sr .full kp.publicKey.serialize
      kp.privateKey.bytes.toList preKeyId recPad hsret56 hrecPad]
    sep_rw [hkp_repack]; sep_rw [hheap_mono]; sep_cancel
  · simp at hLen

/-- Symbol-addressed `PreKeyRecord::new` contract on `DeserHeap0` (`0-sorry` wrapper). -/
theorem pre_key_record_new_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr kpPtr : BitVec 64) (dqKp : Dfrac) (preKeyId : BitVec 32) (kp : KeyPair)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr preKeyRecordNewSym) ctx
      (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp preKeyId kp
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pk_rec_new]
  exact pre_key_record_new_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr kpPtr dqKp preKeyId kp
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 3. `PreKeyRecord::public_key` (ProofLib V5, Zero-Allocation) -/

private theorem protoKeygen02_ab1_eq {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoKeygen02_hints.frameSize protoKeygen02_hints.chunks ab) :
    ab 1 = ab 0 + 88#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h88 : BitVec.ofInt 64 ((-8 : Int) - ProofLib.Arm64.V4.frameChunksLocalBaseOff
      protoKeygen02_hints.frameSize protoKeygen02_hints.chunks) = 88#64 := by decide
  simpa only [h88] using ProofLib.Arm64.V4.frameChunksAb_satisfies_rel sp0
    protoKeygen02_hints.frameSize protoKeygen02_hints.chunks 1 (-8) (by decide)

private theorem public_key_deserialize_any_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hplP : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      { stackNeed := 0
        pre := fun rb => ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧
            rb.x8.toNat + 40 ≤ 2 ^ 64 ∧ rb.x0.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.x8 40 ∗ ptsTo rb.x0 dqSlice bs
        post := fun rb _ => ptsTo rb.x0 dqSlice bs ∗ CurvePubKeyResultOwn rb.x8 .full (PublicKey.deserialize bs) } := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  exact Reaches.mono_pre (by dsimp only [publicKeyDeserializeSpec]; sep_frame)
    ((AbiCallOk.def_iff.mp (public_key_deserialize_sym_ok (onExit := onExit)
      rb.x8 rb.x0 dqSlice bs hplP hcore hlog hlog_align hlog_bnd)) rb cap hsp hcap)

private theorem ptsTo_pk32_overlap (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsTo p .full (bs.take 4) ∗ ptsToUninit (p + 4#64) 3) ⊢
      |==> (ptsTo p .full (bs.take 3) ∗ ptsToUninit (p + 3#64) 4) := by
  have h1 : bs.take 4 = bs.take 3 ++ (bs.drop 3).take 1 := by list_solve
  rw [h1, ptsTo_append (by simp [h32])]; simp only [List.length_take, h32, show min 3 32 = 3 by decide]
  have hu : (ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 3) = ptsToUninit (p + 3#64) 4 := by
    rw [ptsToUninit_add (addr := p + 3#64) (m := 1) (n := 3) (by decide)]; simp only [BitVec.add_assoc]; rfl
  have hdem : ptsTo (p + 3#64) .full ((bs.drop 3).take 1) ⊢ |==> ptsToUninit (p + 3#64) 1 := by
    simpa only [show ((bs.drop 3).take 1).length = 1 by simp [h32]] using
      ptsTo_uninit_of_full (p + 3#64) ((bs.drop 3).take 1)
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hdem Entails.rfl)
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by rw [← hu]; sep_perm))))

private theorem ptsTo_pk32_join (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsTo p .full (bs.take 3) ∗ ptsTo (p + 3#64) .full ((bs.drop 3).take 4) ∗
     ptsTo (p + 7#64) .full ((bs.drop 7).take 2) ∗ ptsTo (p + 9#64) .full ((bs.drop 9).take 4) ∗
     ptsTo (p + 13#64) .full ((bs.drop 13).take 2) ∗ ptsTo (p + 15#64) .full ((bs.drop 15).take 8) ∗
     ptsTo (p + 23#64) .full ((bs.drop 23).take 8) ∗ ptsTo (p + 31#64) .full ((bs.drop 31).take 1)) =
    ptsTo p .full bs := by
  have hs : bs = bs.take 3 ++ (bs.drop 3).take 4 ++ (bs.drop 7).take 2 ++ (bs.drop 9).take 4 ++
      (bs.drop 13).take 2 ++ (bs.drop 15).take 8 ++ (bs.drop 23).take 8 ++ (bs.drop 31).take 1 := by list_solve
  conv => rhs; rw [hs]
  rw [ptsTo_append (by simp [h32]), ptsTo_append (by simp [h32]), ptsTo_append (by simp [h32]),
      ptsTo_append (by simp [h32]), ptsTo_append (by simp [h32]), ptsTo_append (by simp [h32]),
      ptsTo_append (by simp [h32])]
  simp only [List.length_append, List.length_take, List.length_drop, h32,
    show min 3 32 = 3 by decide, show min 4 (32 - 3) = 4 by decide, show min 2 (32 - 7) = 2 by decide,
    show min 4 (32 - 9) = 4 by decide, show min 2 (32 - 13) = 2 by decide, show min 8 (32 - 15) = 8 by decide,
    show min 8 (32 - 23) = 8 by decide]; sep_perm

private theorem ptsTo_pair2_u8 (p : BitVec 64) (b0 b1 : BitVec 8) :
    ptsTo p .full [b0, b1] = (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1) := by
  simpa only [ptsToU8, List.length_singleton, List.cons_append, List.nil_append] using
    ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)

private theorem uninit_48_ok_v5 {p : BitVec 64} :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 4 ∗ ptsToUninit (p + 12#64) 3 ∗
      ptsToUninit (p + 15#64) 2 ∗ ptsToUninit (p + 17#64) 4 ∗ ptsToUninit (p + 21#64) 2 ∗
      ptsToUninit (p + 23#64) 8 ∗ ptsToUninit (p + 31#64) 8 ∗ ptsToUninit (p + 39#64) 1 ∗
      ptsToUninit (p + 40#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 36) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64) (m := 3) (n := 33) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64) (m := 2) (n := 31) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64 + 2#64) (m := 4) (n := 27) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64 + 2#64 + 4#64) (m := 2) (n := 25) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64 + 2#64 + 4#64 + 2#64) (m := 8) (n := 17) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64 + 2#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 9) (by decide),
      ptsToUninit_add (addr := p + 8#64 + 4#64 + 3#64 + 2#64 + 4#64 + 2#64 + 8#64 + 8#64) (m := 1) (n := 8) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_48_err_v5 {p : BitVec 64} :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)]; simp only [BitVec.add_assoc]; rfl

/-- Zero-allocation `PreKeyRecord::public_key` atom contract (`C05`). -/
theorem pre_key_record_public_key_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordPublicKeyAtom.id) ctx
      (preKeyRecordPublicKeySpec block sretPtr selfPtr dqSelf pubBytes privBytes preKeyId) := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordPublicKeyAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded preKeyRecordPublicKeyAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  have hdeser := public_key_deserialize_any_sym_ok (onExit := onExit)
    dqSelf pubBytes hplP hcore hlog hlog_align hlog_bnd
  refine abiCallOk_of_midFn_ext_sret_first 99 0 1 protoKeygen02_l2
    [Arm64ExtCallee.ofAbiCallOkSret 0 1 2 (pl.symAddr publicKeyDeserializeSym)
      (fun sr xs => match xs with
        | [p, len] =>
          ⌜len = BitVec.ofNat 64 pubBytes.length ∧ pubBytes.length < 2 ^ 63 ∧
            sr.toNat + 40 ≤ 2 ^ 64 ∧ p.toNat + pubBytes.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit sr 40 ∗ ptsTo p dqSelf pubBytes
        | _ => ⌜False⌝)
      (fun sr xs => match xs with
        | [p, _] =>
          ptsTo p dqSelf pubBytes ∗
          CurvePubKeyResultOwn sr .full (PublicKey.deserialize pubBytes)
        | _ => emp)
      (fun _ => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.rfl) hdeser] 96
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [selfPtr] ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pubBytes.length < 2 ^ 63⌝ ∗
      ptsToUninit sretPtr 48 ∗ PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId)
    (fun _ _ => ResultNeg2Own block 32 PublicKeyAt sretPtr .full (PublicKey.deserialize pubBytes) ∗
      PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId)
    (fun rb => by
      dsimp only [preKeyRecordPublicKeySpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, h48, hlen⟩ =>
        pure_sepConj_intro_left ⟨hx8, congrArg (fun x => [x]) hx0, h48, hlen⟩ Entails.rfl)
    (fun _ _ => by dsimp only [preKeyRecordPublicKeySpec]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      protoKeygen02_lowerSoundWith onExit pl ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 99 96 _ d.sym) hcode hven
        (fun d hd => by
          simp only [protoKeygen02_hints, List.mem_singleton] at hd; subst hd
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOkSret])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun d hd => by
          simp only [protoKeygen02_hints, List.mem_singleton] at hd; subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret, publicKeyDeserializeSym]⟩)))
    (fun sr xs hLen => ?_) (hStack := by dsimp only [preKeyRecordPublicKeySpec]; decide)
  rcases xs with _ | ⟨x0, _ | _⟩
  · simp at hLen
  · ipm enter as [hCtx, [pure hPre, [hSret, hRec]]]
    rcases hPre with ⟨rfl, hEqX, hsret48, hpubLen63⟩; cases hEqX
    have hRecElim : PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId ⊢
        ∃ₛ recPad : List (BitVec 8), ⌜selfPtr.toNat + 56 ≤ 2 ^ 64 ∧ recPad.length = 4⌝ ∗
          RustVecU8Own block selfPtr dqSelf pubBytes ∗ RustVecU8Own block (selfPtr + 24#64) dqSelf privBytes ∗
          ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗ ptsTo (selfPtr + 52#64) dqSelf recPad := by
      unfold PreKeyRecordOwn; exact Entails.rfl
    ipm have ⟨recPad, [pure hRecP, [hPubVec, [hPrivVec, [hId32, hRecPadMem]]]]⟩ consuming hRec by hRecElim
    rcases hRecP with ⟨hrec56, hrecPad⟩
    ipm have ⟨pubCap, ⟨pubPtr, [pure hVecP, [hPtr64, [hLen64, [hPubMem, hVecTail]]]]⟩⟩
      consuming hPubVec by rustVecU8_expose block selfPtr dqSelf pubBytes
    rcases hVecP with ⟨hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩; ipm exit
    have hRepackRec : (ptsToU64 (selfPtr + 8#64) dqSelf pubPtr ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubBytes.length) ∗
        ptsTo pubPtr dqSelf pubBytes ∗ VecU8TailOwn block selfPtr pubPtr dqSelf pubCap pubBytes ∗
        RustVecU8Own block (selfPtr + 24#64) dqSelf privBytes ∗ ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗
        ptsTo (selfPtr + 52#64) dqSelf recPad) ⊢
        PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId := by
      sep_rw [rustVecU8_repack block selfPtr pubPtr dqSelf pubCap pubBytes hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
      exact preKeyRecordOwn_intro block selfPtr dqSelf pubBytes privBytes preKeyId recPad hrec56 hrecPad
    prog_inline; intro ab hab
    have hab1 : ab 1 = ab 0 + 88#64 := protoKeygen02_ab1_eq hab
    prog_alloca_split (ab 0) into [8, 40, 8, 1, 7]; prog_alloca_split (ab 1) into [4, 2, 2]
    ipm enter as [hOuter, [pure hab0, [hA0, [pure hab1b, [hA1, _]]]]]; ipm exit
    prog_steps_block
    prog_ext_call! => _
    · exact ⟨rfl, hpub63, by bv_omega, hpub_bnd⟩
    rcases publicKeyDeserialize_cases pubBytes with ⟨pk, hdec⟩ | hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩
    · ipm enter as [hCallOut, hFrame]; ipm have [hPubMem', hRes] from hyp hCallOut
      have hResUnf : CurvePubKeyResultOwn (ab 0 + 8#64) .full (PublicKey.deserialize pubBytes) ⊢
          ∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧
            (ab 0 + 9#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToU8 (ab 0 + 8#64) .full 0#8 ∗
            ptsTo (ab 0 + 9#64) .full pk.bytes.toList ∗ ptsTo (ab 0 + 41#64) .full pad7 := by
        rw [hdec]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
        exact sepExists_mono fun _ => by simp only [BitVec.add_assoc]; sep_frame
      ipm have ⟨pad7, [pure hP7, [hTag, [hPk32, hPad7]]]⟩ consuming hRes by hResUnf
      rcases hP7 with ⟨_, hpad7_len, _⟩; ipm exit
      have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
      conv => lhs; simp only [BitVec.add_assoc, uninit_48_ok_v5, hab1,
        show (88#64 : BitVec 64) + 4#64 = 92#64 by decide, show (88#64 : BitVec 64) + 6#64 = 94#64 by decide]
      prog_pure; prog_materialize (sr + 40#64); intro pad8 hpad8
      prog_materialize (ab 0); intro pad0 hpad0; prog_steps_block
      have hbuf41 : (ptsTo (ab 0) .full pad0 ∗ ptsToU8 (ab 0 + 8#64) .full 0#8 ∗
          ptsTo (ab 0 + 9#64) .full pk.bytes.toList) = ptsTo (ab 0) .full (pad0 ++ [0#8] ++ pk.bytes.toList) := by
        dsimp only [ptsToU8]; rw [ptsTo_append (by simp [hpad0, hpk32]), ptsTo_append (by simp [hpad0])]
        simp only [List.length_append, hpad0, List.length_singleton]; sep_perm
      have hbuf41_len : (pad0 ++ [0#8] ++ pk.bytes.toList).length = 41 := by simp [hpad0, hpk32]
      have hdrop_buf : ∀ k, List.drop (9 + k) (pad0 ++ [0#8] ++ pk.bytes.toList) = pk.bytes.toList.drop k := fun k => by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hpad0]), List.nil_append]; simp [hpad0]
      have hE : ∀ (w : ProofLib.V4.MemW) (n : Nat), n + w.bytes ≤ 41 →
          Val.encodeLE w (Val.decodeLE w (List.take w.bytes (List.drop n (pad0 ++ [0#8] ++ pk.bytes.toList)))) =
          List.take w.bytes (List.drop n (pad0 ++ [0#8] ++ pk.bytes.toList)) := fun w n hn =>
        ProofLib.V4.Val.encodeLE_decodeLE w (by rw [List.length_take, List.length_drop, hbuf41_len]; omega)
      sep_rw [Entails.of_eq hbuf41]; prog_steps
      have hShiftOut : (ptsTo (sr + 8#64) .full (pk.bytes.toList.take 4) ∗ ptsToUninit (sr + 12#64) 3) ⊢
          |==> (ptsTo (sr + 8#64) .full (pk.bytes.toList.take 3) ∗ ptsToUninit (sr + 11#64) 4) := by
        simpa only [BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 by decide,
          show (8#64 : BitVec 64) + 3#64 = 11#64 by decide] using ptsTo_pk32_overlap (sr + 8#64) pk.bytes.toList hpk32
      rw [hE .w32 9 (by decide), hdrop_buf 0]; conv => lhs; simp only [ProofLib.V4.MemW.bytes, List.drop_zero]
      refine entails_bupd_step (by sep_cancel; exact Entails.rfl) hShiftOut ?_; prog_steps
      have hByte40 : [(pad0 ++ [0#8] ++ pk.bytes.toList)[40]] = (pk.bytes.toList.drop 31).take 1 := by
        rw [← hdrop_buf 31, List.drop_eq_getElem_cons (l := pad0 ++ [0#8] ++ pk.bytes.toList) (i := 40) (by omega)]; rfl
      rw [hE .w32 12 (by decide), hE .w16 16 (by decide), hE .w32 18 (by decide), hE .w16 22 (by decide),
          hE .w64 24 (by decide), hE .w64 32 (by decide), hE .w64 32 (by decide),
          hdrop_buf 3, hdrop_buf 7, hdrop_buf 9, hdrop_buf 13, hdrop_buf 15, hdrop_buf 23]
      conv => lhs; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64,
        ProofLib.V4.MemW.bytes]; simp only [↓reduceDIte, hByte40]
      have hL1 : ((pk.bytes.toList.drop 31).take 1).length = 1 := by simp [hpk32]
      have hL2 : ((pk.bytes.toList.drop 13).take 2).length = 2 := by simp [hpk32]
      have hL4 : ((pk.bytes.toList.drop 9).take 4).length = 4 := by simp [hpk32]
      have hL8 : ((pk.bytes.toList.drop 23).take 8).length = 8 := by simp [hpk32]
      rw [show (ab 0 + 88#64) = ab 1 by exact hab1.symm,
          show (ab 0 + 92#64) = ab 1 + 4#64 by rw [hab1]; bv_omega,
          show (ab 0 + 94#64) = ab 1 + 6#64 by rw [hab1]; bv_omega]
      prog_reclaim; rw [hdec]
      dsimp only [ResultNeg2Own, PublicKeyAt, resultOkNeg2Word, matchGprList, ptsToU64]
      have hJoinOut : (ptsTo (sr + 8#64) .full (pk.bytes.toList.take 3) ∗
          ptsTo (sr + 11#64) .full ((pk.bytes.toList.drop 3).take 4) ∗
          ptsTo (sr + 15#64) .full ((pk.bytes.toList.drop 7).take 2) ∗
          ptsTo (sr + 17#64) .full ((pk.bytes.toList.drop 9).take 4) ∗
          ptsTo (sr + 21#64) .full ((pk.bytes.toList.drop 13).take 2) ∗
          ptsTo (sr + 23#64) .full ((pk.bytes.toList.drop 15).take 8) ∗
          ptsTo (sr + 31#64) .full ((pk.bytes.toList.drop 23).take 8) ∗
          ptsTo (sr + 39#64) .full ((pk.bytes.toList.drop 31).take 1)) = ptsTo (sr + 8#64) .full pk.bytes.toList := by
        simpa only [BitVec.add_assoc, show (8#64 : BitVec 64) + 3#64 = 11#64 by decide,
          show (8#64 : BitVec 64) + 7#64 = 15#64 by decide, show (8#64 : BitVec 64) + 9#64 = 17#64 by decide,
          show (8#64 : BitVec 64) + 13#64 = 21#64 by decide, show (8#64 : BitVec 64) + 15#64 = 23#64 by decide,
          show (8#64 : BitVec 64) + 23#64 = 31#64 by decide, show (8#64 : BitVec 64) + 31#64 = 39#64 by decide] using
          ptsTo_pk32_join (sr + 8#64) pk.bytes.toList hpk32
      sep_rw [Entails.of_eq hJoinOut]; sep_rw [hRepackRec]; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ pad8)
      refine pure_sepConj_intro_left ⟨hsret48, by decide, hpad8⟩ ?_; sep_cancel; bv_omega
    · ipm enter as [hCallOut, hFrame]; ipm have [hPubMem', hRes] from hyp hCallOut
      have hResUnf : CurvePubKeyResultOwn (ab 0 + 8#64) .full (PublicKey.deserialize pubBytes) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail24 : List (BitVec 8),
            ⌜(ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
            ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsTo (ab 0 + 9#64) .full pad7 ∗
            ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsTo (ab 0 + 24#64) .full tail24 := by
        rw [hdec]; dsimp only [CurvePubKeyResultOwn]; simp only [BitVec.add_assoc]; exact Entails.rfl
      ipm have ⟨pad7, ⟨tail24, [pure hP, [hTag, [hPad7, [hDisc, hTail]]]]⟩⟩ consuming hRes by hResUnf
      rcases hP with ⟨_, hpad7_len, htail24_len⟩; ipm exit
      conv => lhs; simp only [uninit_48_err_v5]
      prog_pure; prog_materialize (sr + 16#64); intro mid32 hmid32; prog_steps
      rw [show (1#32).slt (BitVec.zeroExtend 32 (BitVec.truncate 8 0#64)) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps
      rw [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 0#64)) != 0#32) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps; prog_reclaim
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, matchGprList]
      conv => rhs; rw [hdec]; dsimp only [ResultNeg2Own]
      sep_rw [hRepackRec]
      sep_rw [spe_copy_err_intro (block := block) (err := .noKeyTypeIdentifier) (w1 := 9223372036854775815#64)
        7 hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32]; sep_cancel
    · ipm enter as [hCallOut, hFrame]; ipm have [hPubMem', hRes] from hyp hCallOut
      have hResUnf : CurvePubKeyResultOwn (ab 0 + 8#64) .full (PublicKey.deserialize pubBytes) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail30 : List (BitVec 8),
            ⌜(ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
            ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsTo (ab 0 + 9#64) .full pad7 ∗
            ptsToU8 (ab 0 + 16#64) .full 1#8 ∗ ptsToU8 (ab 0 + 17#64) .full t ∗
            ptsTo (ab 0 + 18#64) .full tail30 := by
        rw [hdec]; dsimp only [CurvePubKeyResultOwn]; simp only [BitVec.add_assoc, ptsTo_pair2_u8]
        exact sepExists_mono fun _ => sepExists_mono fun _ => by sep_frame
      ipm have ⟨pad7, ⟨tail30, [pure hP, [hTag, [hPad7, [hDisc, [hT, hTail]]]]]⟩⟩ consuming hRes by hResUnf
      rcases hP with ⟨_, hpad7_len, htail30_len⟩; ipm exit
      conv => lhs; simp only [uninit_48_err_v5]
      prog_pure; prog_materialize (sr + 16#64); intro mid32 hmid32; prog_steps; prog_reclaim
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, matchGprList]
      conv => rhs; rw [hdec]; dsimp only [ResultNeg2Own]
      sep_rw [hRepackRec]
      sep_rw [spe_copy_err_intro (block := block) (err := .badKeyType t) (w1 := 9223372036854775816#64)
        8 hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32]; sep_cancel
    · ipm enter as [hCallOut, hFrame]; ipm have [hPubMem', hRes] from hyp hCallOut
      have hResUnf : CurvePubKeyResultOwn (ab 0 + 8#64) .full (PublicKey.deserialize pubBytes) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail16 : List (BitVec 8),
            ⌜(ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
            ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsTo (ab 0 + 9#64) .full pad7 ∗
            ptsToU64 (ab 0 + 16#64) .full 2#64 ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 n) ∗
            ptsTo (ab 0 + 32#64) .full tail16 := by
        rw [hdec]; dsimp only [CurvePubKeyResultOwn]; simp only [BitVec.add_assoc]; exact Entails.rfl
      ipm have ⟨pad7, ⟨tail16, [pure hP, [hTag, [hPad7, [hDisc, [hN, hTail]]]]]⟩⟩ consuming hRes by hResUnf
      rcases hP with ⟨_, hpad7_len, htail16_len⟩; ipm exit
      conv => lhs; simp only [uninit_48_err_v5]
      prog_pure; prog_materialize (sr + 16#64); intro mid32 hmid32; prog_steps
      rw [show (1#32).slt (BitVec.zeroExtend 32 (BitVec.truncate 8 2#64)) = true by decide]
      simp only [↓reduceIte]; prog_steps
      rw [show (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 2#64)) != 2#32) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps; prog_reclaim
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, matchGprList]
      conv => rhs; rw [hdec]; dsimp only [ResultNeg2Own]
      sep_rw [hRepackRec]
      sep_rw [spe_copy_err_intro (block := block) (err := .badKeyLength n) (w1 := 9223372036854775817#64)
        9 hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32]; sep_cancel
  · simp at hLen

/-- Symbol-addressed `PreKeyRecord::public_key` contract (`0-sorry` wrapper). -/
theorem pre_key_record_public_key_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) :
    AbiCallOk onExit (pl.symAddr preKeyRecordPublicKeySym) ctx
      (preKeyRecordPublicKeySpec block sretPtr selfPtr dqSelf pubBytes privBytes preKeyId) := by
  rw [hplK.sym_pk_rec_public_key]
  exact pre_key_record_public_key_atom_ok block hplP hplK hcore hctxK hlog hlog_align hlog_bnd
    sretPtr selfPtr dqSelf pubBytes privBytes preKeyId

end LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps
