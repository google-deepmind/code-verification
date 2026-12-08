/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey6 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoPreKeyDeserDecomp
import ProofLib.VDec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue

/-!
# Unified `P043` `PreKeyRecord::deserialize` VDec Proof & `MallocngIface` Contracts (`Protocol.CodecsPreKey`)

Proves the unified allocator-parametric `P043` entry point (`pre_key_record_deserialize_gen_atom_ok`)
via `ProtoPreKeyDeserDecomp` and instantiates it for `MallocngIface`
(`pre_key_record_deserialize_atom_ok`, `pre_key_record_deserialize_sym_ok`,
`pre_key_record_deserialize_sym_32k_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey skipField mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (
  PreKeyRecord PreKeyRecordStructure decodeFieldsLoop skipUnknown
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx decodeVarintSlowSym decodeErrorPushSym decodeErrorFromKindSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own PreKeyRecordOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn speTagBaseWord
  ProstKindNonOwning ProstStackEntry ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr SliceRefOwn DecodeVarintSlowPost decodeVarintSlowCallSpec
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec invalidVarintKindWord
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec
  drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProtocolProstPrimitives ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  mergeVarintField decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom
  prostSkipFieldAtom decodeVarintSliceSpec prostInt32MergeSpec prostBytesMergeVecSpec
  prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  preKeyRecordDeserializeSym FILE_CAP DECODE_SPK_PHYS DECODE_SPK_SLOTS
  PreKeyRecordResultOwn preKeyRecordDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostDecodeSubStack_bounds
  prostLoopPhys prostLoopSlots prostLoop_le_budget
  prostBytesMergeStepPhys_le prostCost72_bounds prostPush0_facts
  prostKindNonOwning_of_word prostDecodeErrInner_to_box4 prostDecodeErr0Own_to_box4
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  ptsToU64_pair_eq ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend64_bit63 signExtend32_ze64_bit31 decodeVarint_cons_bit7_false
  decodeVarintAux_suffix varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  drop_chain suffix_of_drop_k skipField_some_suffix mergeBytes_some_suffix
  mergeUint32_some_suffix mergeVarintField_eq_mergeUint32
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff
  lsr_w_3_toNat pkr_mergeField_some_suffix decodeLoop_step_key_none decodeLoop_step_key_some
  lsr32_bne_zero_iff bv32_eq_ofNat_iff trunc32_ze64 ubfm64_lsr32_eq ubfm32_lsr3_eq
  decodeKey_of_ge32 decodeKey_of_wt_none decodeKey_of_tag0 decodeKey_of_valid
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey3 (preKeyRecordDeserializeAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey6 (
  pkrResOfLoop PkrLoopBackend
  pkrBytesMergeSpec pkrInt32MergeSpec pkrSkipFieldSpec
  pkrDecodeVarintSliceSpec pkrDecodeVarintSlowSpec
)
open LibsignalBinary.Generated.Protocol (
  cst16_off3e0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_126Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_82Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom
)
open GeneratedLean.VDec.ProtoPreKeyDeserDecomp (
  protoPreKeyDeserMachCFG protoPreKeyDeserHints protoPreKeyDeserIR
  protoPreKeyDeser_decompiled protoPreKeyDeser_all64
)
open VDec.IR (IRReaches wpOps_call0 wpOps_call1 wpOps_call2 sepPure_intro)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VDec.High (fuse_add_NE fuse_sub_HI fuse_sub_CS fuse_sub_CC fuse_sub_EQ fuse_sub_NE)

attribute [local irreducible] prostDecodeSubStack PreKeyRecordResultOwn

/-! ## 1. VDec Helpers for `PreKeyRecord::deserialize` -/

private theorem sp0_off_bd {sp0 : BitVec 64} {off sz : Nat}
    (h : sp0.toNat + 208 ≤ 2 ^ 64) (hle : off + sz ≤ 208) :
    (sp0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (sp0 + BitVec.ofNat 64 off).isLt
  · have h1 : off < 2 ^ 64 := by omega
    have h2 : sp0.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega

private theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) :=
  AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

private theorem cst16_off3e0_bytes_eq :
    cst16_off3e0Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide

private theorem le128_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
    List.drop_zero, List.take_of_length_le (by omega)]

private theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; constructor
  · intro heq; have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht
  · intro h0; subst h0; rfl

private theorem ne_cap_add1 {cap : Nat} (h : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  rw [fuse_add_NE]; simp only [bne_iff_ne, ne_eq]; intro heq
  have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

private theorem uninit_split (base : BitVec 64) (a b total : Nat) (hab : a + b ≤ total)
    (hb : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗ ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h1 := ptsToUninit_add (addr := base + BitVec.ofNat 64 a) (m := b) (n := total - (a + b)) (by omega)
  rw [show b + (total - (a + b)) = total - a by omega] at h1
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h1

private theorem uninit_split2 {a a' : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64 := by decide)
    (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit a' n) := by
  subst ha; exact ptsToUninit_add h

private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hlen : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst hlen; exact ptsTo_uninit_of_full a bs
private theorem bupd_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := bupd_u (by simp)
private theorem bupd_u32 (a : BitVec 64) (v : BitVec 32) : ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := bupd_u (by simp)
private theorem bupd_join_u {A B : SepProp} {a a' : BitVec 64} {m n : Nat}
    (h1 : A ⊢ |==> ptsToUninit a m) (h2 : B ⊢ |==> ptsToUninit a' n)
    (h : m + n ≤ 2 ^ 64 := by decide) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    (A ∗ B) ⊢ |==> ptsToUninit a (m + n) := by
  subst ha; exact Entails.trans (VDec.IR.bupd_sepConj_mono h1 h2) (AtomSep.bupd_mono (Entails.of_eq (ptsToUninit_add h).symm))

private theorem vec_buf_to_uninit (block : BitVec 64 → Nat → SepProp) (buf : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
      |==> (ptsToUninit buf cap ∗ block buf cap) := by
  refine Entails.trans (by sep_perm) (Entails.trans (VDec.IR.bupd_sepConj_mono
    (bupd_join_u (bupd_u (a := buf) (bs := bs) rfl) (bupd_intro (ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length))) (by omega) rfl)
    (bupd_intro _)) ?_)
  rw [show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl

private theorem pkr_cur_pack (sp0 curPtr : BitVec 64) (curBs : List (BitVec 8))
    (hc104 : (sp0 + 104#64).toNat + 8 ≤ 2 ^ 64) (hc32 : (sp0 + 32#64).toNat + 16 ≤ 2 ^ 64)
    (hcData : curPtr.toNat + curBs.length ≤ 2 ^ 64) :
    (ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗
     ptsToU64 (sp0 + 32#64) .full curPtr ∗
     ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) curPtr curBs := by
  unfold ProstBufCursorOwn
  rw [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by bv_omega]
  exact pure_sepConj_intro_left ⟨hc104, hc32, hcData⟩ Entails.rfl

private theorem pack_ok_sret (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 56 ≤ 2 ^ 64)
    (pubCap privCap : Nat) (pubBuf privBuf : BitVec 64) (st : PreKeyRecordStructure)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4)
    (hpub : st.publicKey.length ≤ pubCap ∧ pubCap < 2 ^ 63 ∧ pubBuf ≠ 0#64 ∧ pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hpriv : st.privateKey.length ≤ privCap ∧ privCap < 2 ^ 63 ∧ privBuf ≠ 0#64 ∧ privBuf.toNat + privCap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pubCap) ∗ ptsToU64 (sretPtr + 8#64) .full pubBuf ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) ∗
     ptsToU64 (sretPtr + 32#64) .full privBuf ∗
     ptsTo (sretPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
     (if pubCap = 0 then emp else ptsTo pubBuf .full st.publicKey ∗ ptsToUninit (pubBuf + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ block pubBuf pubCap) ∗
     (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ block privBuf privCap)) ⊢
      PreKeyRecordResultOwn block sretPtr (.ok ⟨st⟩) := by
  have hp16 := ptsToU64_pair_eq (sretPtr + 16#64) (BitVec.ofNat 64 st.publicKey.length) (BitVec.ofNat 64 privCap)
  have hp40a := ptsTo_append (addr := sretPtr + 40#64) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 st.privateKey.length)) (bs2 := leBytes32 st.id ++ pad4) (by simp [hpad4])
  have hp40b := ptsTo_append (addr := sretPtr + 40#64 + 8#64) (dq := .full)
    (bs1 := leBytes32 st.id) (bs2 := pad4) (by simp [hpad4])
  simp only [AtomSep.length_leBytes64, AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd] at hp16 hp40a hp40b
  rw [hp16, List.append_assoc, hp40a, hp40b]
  have hp24 : (sretPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  unfold PreKeyRecordResultOwn PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hsret, hpad4⟩ ?_
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pubCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pubBuf))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ privCap)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ privBuf)))
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨by omega, hpub⟩ Entails.rfl)
    (sepConj_mono (pure_sepConj_intro_left ⟨hp24, hpriv⟩ Entails.rfl) Entails.rfl))
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64, ptsToU32]; sep_perm

private theorem pack_err_sret (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 56 ≤ 2 ^ 64) (mid24 sc16 : List (BitVec 8))
    (hmid24 : mid24.length = 24) (hsc16 : sc16.length = 16) :
    (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) ∗
     ptsTo (sretPtr + 16#64) .full mid24 ∗ ptsTo (sretPtr + 40#64) .full sc16) ⊢
      PreKeyRecordResultOwn block sretPtr (.error .invalidProtobufEncoding) := by
  rw [ptsToU64_pair_eq sretPtr vecNoneNicheWord (speTagBaseWord + 2#64)]
  have h40 : (ptsTo (sretPtr + 16#64) .full mid24 ∗ ptsTo (sretPtr + 40#64) .full sc16) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (mid24 ++ sc16) := by
    have h := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := mid24) (bs2 := sc16) (by simp [hmid24, hsc16])
    rw [hmid24, show (sretPtr + 16#64 : BitVec 64) + 24#64 = sretPtr + 40#64 by bv_omega] at h
    rw [show (sretPtr + 8#64 : BitVec 64) + 8#64 = sretPtr + 16#64 by bv_omega]; exact h.symm
  rw [sepConj_assoc, h40]; unfold PreKeyRecordResultOwn SignalProtocolErrorOwn
  refine pure_sepConj_intro_left hsret (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ (.copy 2 (mid24 ++ sc16)))
  refine pure_sepConj_intro_left (fun _ h => by cases h) ?_
  unfold SignalProtocolErrorValOwn
  exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega, by decide, by simp [hmid24, hsc16]⟩ Entails.rfl

private theorem pack_err_kind48 (p : BitVec 64) (w : BitVec 64) (tail40 : List (BitVec 8)) (h : tail40.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail40) = ptsTo p .full (leBytes64 w ++ tail40) := by
  dsimp only [ptsToU64]; rw [ptsTo_append (by simp [h])]; simp

private theorem pack_err_kind48_pair (p : BitVec 64) (w0 w1 : BitVec 64) (tail32 : List (BitVec 8)) (h : tail32.length = 32) :
    (ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) ∗ ptsTo (p + 16#64) .full tail32) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ tail32)) := by
  rw [← List.append_assoc, ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := tail32) (by simp [h])]; simp

/-! ## 2. Unified VDec Entry Proof (`pre_key_record_deserialize_gen_atom_ok`) -/

set_option maxHeartbeats 1200000 in
theorem pre_key_record_deserialize_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {dqSlice : Dfrac}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (B : PkrLoopBackend ctx m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed)
    (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8))
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hinit : ∀ (sp0 : BitVec 64),
      sp0.toNat + 208 ≤ 2 ^ 64 → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail → bs.length ≤ FILE_CAP →
      (ptsToU64 (sp0 + 48#64) .full 0#64 ∗ ptsToU64 (sp0 + 56#64) .full 1#64 ∗ ptsToU64 (sp0 + 64#64) .full 0#64 ∗
       ptsToU64 (sp0 + 72#64) .full 0#64 ∗ ptsToU64 (sp0 + 80#64) .full 1#64 ∗ ptsToU64 (sp0 + 88#64) .full 0#64 ∗
       m.Heap physAvail slotsAvail) ⊢
      ∃ₛ s0 : B.State, ⌜B.Inv s0 bs.length⌝ ∗ B.Field1Own (sp0 + 48#64) s0 [] ∗ B.Field2Own (sp0 + 72#64) s0 [] ∗ B.Heap s0)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordDeserializeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hro3e0 : ctx ⊢ RODataAtomLoaded cst16_off3e0Atom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have h3e0_pts : ctx ⊢ ⌜(pl.atomAddr cst16_off3e0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr cst16_off3e0Atom.id) .discarded cst16_off3e0Atom.bytes := by
    conv_lhs => rw [AtomSep.pers_dup ctx]
    refine sepConj_mono (Entails.trans (Entails.trans hro3e0 (roDataAtomLoaded_bounds _ _)) ?_)
      (Entails.trans hro3e0 (roDataAtomLoaded_noRelocs rfl))
    rw [← AtomSep.sepConj_emp (⌜_⌝), ← AtomSep.sepConj_emp (⌜_ + 16 ≤ 2 ^ 64⌝)]
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (by have := h.2; change _ + 16 ≤ 2 ^ 64; omega) Entails.rfl
  let physMin := physAvail - physNeed; let slotsMin := slotsAvail - slotsNeed
  let mcs := stackNeed - 208
  let roPts := ptsTo (pl.atomAddr cst16_off3e0Atom.id) .discarded cst16_off3e0Atom.bytes
  let roMem := ⌜(pl.atomAddr cst16_off3e0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ roPts
  let baseSpec := preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
  let spec0 : AbiSpec := { stackNeed := stackNeed, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
  have hsubB := prostDecodeSubStack_bounds m
  have hspec0 : AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx spec0 := by
    let callees := calleeEnvOfList pl protoPreKeyDeserMachCFG.symSigs
      [ fun s => ∃ st curLen outerPtr slPtr curPtr curBs, 1 ≤ curBs.length ∧ curBs.length = curLen ∧ curBs.length ≤ FILE_CAP ∧ B.Inv st curLen ∧
          s = abiCallSpec 1 2 (pkrDecodeVarintSlowSpec m.Heap m.Block B.Heap mcs physMin slotsMin outerPtr slPtr curPtr dqSlice curBs st),
        fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
        fun s => ∃ selfPtr boxPtr kindBytes entry pa sa,
          s = abiCallSpec 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr .full boxPtr kindBytes 0 [] entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)),
        fun s => ∃ kindPtr kindBytes pa sa,
          s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr .full kindBytes pa sa (32 + m.mallocStackNeed)),
        fun s => ∃ boxPtr pa sa, s = abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr 4 pa sa m.freeStackNeed),
        fun s => ∃ st curLen wt tag32 bufPP slPtr restPtr rest, rest.length + 1 ≤ curLen ∧ rest.length ≤ FILE_CAP ∧ B.Inv st curLen ∧
          s = abiCallSpec 4 1 (pkrSkipFieldSpec m.Heap m.Block B.Heap mcs physMin slotsMin wt tag32 bufPP slPtr restPtr dqSlice rest st),
        fun s => (∃ st curLen wt vecPtr bufPP slPtr restPtr oldBs rest, rest.length + 1 ≤ curLen ∧ rest.length ≤ FILE_CAP ∧ B.Inv st curLen ∧
            s = abiCallSpec 3 1 (pkrBytesMergeSpec m.Heap m.Block B.Field1Own B.Field2Own B.Heap B.Inv mcs physMin slotsMin wt vecPtr bufPP slPtr restPtr dqSlice oldBs rest st)) ∨
          (∃ st curLen wt vecPtr bufPP slPtr restPtr oldBs rest, rest.length + 1 ≤ curLen ∧ rest.length ≤ FILE_CAP ∧ B.Inv st curLen ∧
            s = abiCallSpec 3 1 (pkrBytesMergeSpec m.Heap m.Block B.Field2Own B.Field1Own B.Heap B.Inv mcs physMin slotsMin wt vecPtr bufPP slPtr restPtr dqSlice oldBs rest st)),
        fun s => ∃ st curLen wt valPtr bufPP slPtr restPtr oldVal rest, rest.length + 1 ≤ curLen ∧ rest.length ≤ FILE_CAP ∧ B.Inv st curLen ∧
          s = abiCallSpec 3 1 (pkrInt32MergeSpec m.Heap m.Block B.Heap mcs physMin slotsMin wt valPtr bufPP slPtr restPtr dqSlice oldVal rest st),
        fun s => ∃ st curLen srPtr curPtr curBs, 1 ≤ curBs.length ∧ curBs.length = curLen ∧ curBs.length ≤ FILE_CAP ∧
          (∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false) ∧ B.Inv st curLen ∧
          s = abiCallSpec 3 0 (pkrDecodeVarintSliceSpec m.Heap m.Block B.Heap mcs physMin slotsMin srPtr curPtr dqSlice curBs st),
        fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False ]
    have hsym9 : callees.symAddr 9 = pl.atomAddr cst16_off3e0Atom.id := by
      simp only [callees, calleeEnvOfList, protoPreKeyDeserMachCFG, VDec.Lift.symAddrOfSigs,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
    refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
      preKeyRecordDeserializeAtom protoPreKeyDeserMachCFG protoPreKeyDeserHints protoPreKeyDeserIR
      callees spec0 2 0 mcs hcode protoPreKeyDeser_decompiled protoPreKeyDeser_all64
      rfl rfl rfl (hstack := by dsimp only [spec0, mcs, protoPreKeyDeserHints]; omega) ⟨fun _ => rfl, fun _ _ => rfl⟩
      (calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
            cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨st, cl, op, sp, cp, cb, h1, h2, h3, hi, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases varintSlow cb <;> rfl⟩, Nat.le_refl _, B.decode_varint_slow st cl op sp cp cb h1 h2 h3 hi⟩
        | 1 => by
            cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨p, req, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec, mcs]; omega, dealloc_no_refund_in_runtime_ctx m p req pa sa hpl hrt hm⟩
        | 2 => by
            cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨sp, bp, kb, ent, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostDecodeErrorPushCallSpec, mcs]; omega, hwire.prost_err_push_ok sp .full bp kb 0 [] ent pa sa⟩
        | 3 => by
            cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨kp, kb, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostDecodeErrorFromCallSpec, mcs]; omega, hwire.prost_err_from_ok kp .full kb pa sa⟩
        | 4 => by
            cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨bp, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueDecodeErrorBoxSpec, mcs]; omega, drop_glue_decode_error_box_atom_ok m bp 4 pa sa hpl halloc hrt hm⟩
        | 5 => by
            cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨st, cl, wt, t32, bp, sp, rp, rest, h1, h2, hi, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases skipField (2 * rest.length + 2) 100 t32.toNat wt rest <;> rfl⟩, Nat.le_refl _, B.skip_field st cl wt t32 bp sp rp rest h1 h2 hi⟩
        | 6 => by
            cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ hor => by
                rcases hor with ⟨st, cl, wt, vp, bp, sp, rp, ob, rest, h1, h2, hi, hs⟩ | ⟨st, cl, wt, vp, bp, sp, rp, ob, rest, h1, h2, hi, hs⟩
                · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases mergeBytes wt rest <;> rfl⟩, Nat.le_refl _, B.bytes_merge_1 st cl wt vp bp sp rp ob rest h1 h2 hi⟩
                · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases mergeBytes wt rest <;> rfl⟩, Nat.le_refl _, B.bytes_merge_2 st cl wt vp bp sp rp ob rest h1 h2 hi⟩
        | 7 => by
            cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨st, cl, wt, vp, bp, sp, rp, ov, rest, h1, h2, hi, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases mergeVarintField wt rest <;> rfl⟩, Nat.le_refl _, B.int32_merge st cl wt vp bp sp rp ov rest h1 h2 hi⟩
        | 8 => by
            cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
              fun _ ⟨st, cl, sr, cp, cb, h1, h2, h3, hc, hi, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by cases decodeVarint cb <;> rfl⟩, Nat.le_refl _, B.decode_varint_slice st cl sr cp cb h1 h2 h3 hc hi⟩
        | 9 | 10 | 11 | 12 | 13 => by cases h; exact calleeEntryOk_data
        | _ + 14 => by cases h)
      ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
    intro ab args hab
    have ⟨_, hab0_bnd⟩ := hab.1 0 160 rfl
    have hsp0_208 : (ab 0).toNat + 208 ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
    have hsp0_160 : (ab 0).toNat + 160 ≤ 2 ^ 64 := by omega
    rcases hpack : VDec.Lift.packArgsSret 2 args with _ | rb0
    · change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 2 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r2 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    rename_i sretVal ptrVal lenVal
    change IRReaches _ _ _ _ _ _ (spec0.pre { x8 := sretVal, x0 := ptrVal, x1 := lenVal } ∗ ptsToUninit (ab 0) 160 ∗ emp) _
    ir_sep_apply (show spec0.pre { x8 := sretVal, x0 := ptrVal, x1 := lenVal } ⊢
        ⌜(pl.atomAddr cst16_off3e0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ roPts ∗
        ⌜sretVal = sretPtr ∧ ptrVal = slicePtr ∧ lenVal = BitVec.ofNat 64 bs.length ∧
          sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail from by
      dsimp only [spec0, baseSpec, preKeyRecordDeserializeSpec, roMem]; sep_perm)
    ir_pure_left h3e0_bd
    ir_pure_left ⟨hx8, hx0, hx1, hsret56, hs_bd, hbs_cap, hpa_need, hsa_need⟩
    subst sretVal ptrVal lenVal
    let sp0 := ab 0
    have hsp0_split : ptsToUninit sp0 160 =
        (ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 16#64) 16 ∗ ptsToUninit (sp0 + 32#64) 16 ∗
         ptsToUninit (sp0 + 48#64) 16 ∗ ptsToUninit (sp0 + 64#64) 16 ∗ ptsToUninit (sp0 + 80#64) 16 ∗
         ptsToUninit (sp0 + 96#64) 4 ∗ ptsToUninit (sp0 + 100#64) 4 ∗
         ptsToUninit (sp0 + 104#64) 8 ∗ ptsToUninit (sp0 + 112#64) 48) := by
      rw [show ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) by rw [BitVec.add_zero],
        uninit_split sp0 0 16 160 (by decide) hsp0_160, uninit_split sp0 16 16 160 (by decide) hsp0_160,
        uninit_split sp0 32 16 160 (by decide) hsp0_160, uninit_split sp0 48 16 160 (by decide) hsp0_160,
        uninit_split sp0 64 16 160 (by decide) hsp0_160, uninit_split sp0 80 16 160 (by decide) hsp0_160,
        uninit_split sp0 96 4 160 (by decide) hsp0_160, uninit_split sp0 100 4 160 (by decide) hsp0_160,
        uninit_split sp0 104 8 160 (by decide) hsp0_160, BitVec.add_zero]
    have hres_post : ∀ (res : Except SignalProtocolError PreKeyRecord) (pa sa : Nat),
        res = PreKeyRecord.deserialize bs → physMin ≤ pa → slotsMin ≤ sa →
        (ptsToUninit sp0 160 ∗ PreKeyRecordResultOwn m.Block sretPtr res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) ⊢
          (abiCallSpecSret 2 0 spec0).post [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] [] ∗
            VDec.IR.allocasUninit ab protoPreKeyDeserIR.allocas 0 := by
      intro res pa sa hres hpa hsa
      dsimp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec, preKeyRecordDeserializeSpec, VDec.IR.allocasUninit]
      simp only [hres]
      refine Entails.trans (by sep_cancel : _ ⊢ (PreKeyRecordResultOwn m.Block sretPtr (PreKeyRecord.deserialize bs) ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) ∗ (ptsToUninit sp0 160 ∗ emp)) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl
    let tpost := (abiCallSpecSret 2 0 spec0).post [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)]
    let post := fun rv : List VDec.IR.Val =>
      tpost rv ∗ VDec.IR.allocasUninit ab protoPreKeyDeserIR.allocas 0
    change IRReaches protoPreKeyDeserIR callees ab post 0 _ _ tpost
    -- Shared B27: ok return
    have hOk27 : ∀ (st : PreKeyRecordStructure) (pubCap privCap : Nat) (pubBuf privBuf : BitVec 64)
        (pad4 : List (BitVec 8)) (pa sa : Nat),
        PreKeyRecord.deserialize bs = .ok ⟨st⟩ → physMin ≤ pa → slotsMin ≤ sa → pad4.length = 4 →
        (st.publicKey.length ≤ pubCap ∧ pubCap < 2 ^ 63 ∧ pubBuf ≠ 0#64 ∧ pubBuf.toNat + pubCap ≤ 2 ^ 64) →
        (st.privateKey.length ≤ privCap ∧ privCap < 2 ^ 63 ∧ privBuf ≠ 0#64 ∧ privBuf.toNat + privCap ≤ 2 ^ 64) →
        IRReaches protoPreKeyDeserIR callees ab post 27
          [.i64 sretPtr, .i64 (BitVec.ofNat 64 pubCap), .i64 pubBuf,
           .v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 st.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) 0),
           .i64 privBuf]
          (ptsToUninit sp0 16 ∗ ptsTo (sp0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
           ptsToUninit (sp0 + 32#64) 128 ∗ ptsToUninit sretPtr 56 ∗
           (if pubCap = 0 then emp else ptsTo pubBuf .full st.publicKey ∗ ptsToUninit (pubBuf + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ m.Block pubBuf pubCap) ∗
           (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ m.Block privBuf privCap) ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
      intro st pubCap privCap pubBuf privBuf pad4 pa sa hres hpa hsa hpad4 hpub hpriv
      have hsret_sp : ptsToUninit sretPtr 56 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 16) := by
        rw [show ptsToUninit sretPtr 56 = ptsToUninit (sretPtr + 0#64) (56 - 0) by rw [BitVec.add_zero],
          uninit_split sretPtr 0 16 56 (by decide) hsret56, uninit_split sretPtr 16 16 56 (by decide) hsret56,
          uninit_split sretPtr 32 8 56 (by decide) hsret56, BitVec.add_zero]
      refine IRReaches.bupd_post (IRReaches.conseq (by rw [hsret_sp]; exact Entails.rfl) ?_)
      ir_enter; ir_steps
      rw [le128_roundtrip (by simp [hpad4]), le128_roundtrip (by simp)]
      have hjoin160 : (ptsTo sp0 .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
          ptsTo (sp0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4) ∗
          ptsToUninit (sp0 + 32#64) 128) ⊢ |==> ptsToUninit sp0 160 := by
        have hlen16 : (leBytes64 (BitVec.ofNat 64 st.privateKey.length) ++ leBytes32 st.id ++ pad4).length = 16 := by simp [hpad4]
        exact Entails.trans (by sep_perm) (bupd_join_u
          (bupd_join_u (bupd_u (a := sp0) hlen16) (bupd_u (a := sp0 + 16#64) hlen16))
          (bupd_intro (ptsToUninit (sp0 + 32#64) 128)))
      refine Entails.trans (by sep_perm) (Entails.trans (VDec.IR.bupd_sepConj_mono hjoin160 (bupd_intro _)) (AtomSep.bupd_mono ?_))
      refine Entails.trans ?_ (hres_post (.ok ⟨st⟩) pa sa hres.symm hpa hsa)
      sep_rw [pack_ok_sret m.Block sretPtr hsret56 pubCap privCap pubBuf privBuf st pad4 hpad4 hpub hpriv]
      sep_perm
    -- Shared B37: drop DecodeError + write InvalidProtobufEncoding to sretPtr
    have hErr37 : ∀ (errBox : BitVec 64) (pa sa : Nat),
        PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding → physMin ≤ pa → slotsMin ≤ sa →
        IRReaches protoPreKeyDeserIR callees ab post 37 [.i64 errBox, .i64 sretPtr]
          (ptsToUninit sp0 160 ∗ ptsToUninit sretPtr 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
      intro errBox pa sa hres hpa hsa
      have hsp16 : ptsToUninit sp0 160 = (ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 16#64) 144) :=
        ptsToUninit_add (addr := sp0) (m := 16) (n := 144) (by decide)
      have hsr_sp : ptsToUninit sretPtr 56 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 24 ∗ ptsToUninit (sretPtr + 40#64) 16) := by
        rw [show ptsToUninit sretPtr 56 = ptsToUninit (sretPtr + 0#64) (56 - 0) by rw [BitVec.add_zero],
          uninit_split sretPtr 0 16 56 (by decide) hsret56, uninit_split sretPtr 16 24 56 (by decide) hsret56, BitVec.add_zero]
      refine IRReaches.materialize_uninit_pre sp0 16 (by rw [hsp16]; sep_perm) fun sc16 hsc16 => ?_
      refine IRReaches.materialize_uninit_pre (sretPtr + 16#64) 24 (by rw [hsr_sp]; sep_perm) fun mid24 hmid24 => ?_
      refine IRReaches.bupd_post ?_
      ir_enter
      refine wpOps_call0 (spec := abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errBox 4 pa sa m.freeStackNeed))
        (R := ptsTo sp0 .full sc16 ∗ ptsToUninit (sp0 + 16#64) 144 ∗ ptsToUninit sretPtr 16 ∗
          ptsTo (sretPtr + 16#64) .full mid24 ∗ ptsToUninit (sretPtr + 40#64) 16 ∗ ptsTo slicePtr dqSlice bs ∗ roPts)
        ⟨errBox, pa, sa, rfl⟩
        (by ir_abi_simp; dsimp only [dropGlueDecodeErrorBoxSpec]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro rfl Entails.rfl))) ?_
      ir_abi_simp; dsimp only [dropGlueDecodeErrorBoxSpec]
      ir_steps; rw [hsym9]; dsimp only [roPts]; rw [cst16_off3e0_bytes_eq]
      ir_steps
      rw [le128_roundtrip hsc16, le128_roundtrip (by simp)]
      have hj160 : (ptsTo sp0 .full sc16 ∗ ptsToUninit (sp0 + 16#64) 144) ⊢ |==> ptsToUninit sp0 160 :=
        bupd_join_u (bupd_u hsc16) (bupd_intro (ptsToUninit (sp0 + 16#64) 144))
      refine Entails.trans (by sep_perm) (Entails.trans (VDec.IR.bupd_sepConj_mono hj160 (bupd_intro _)) (AtomSep.bupd_mono ?_))
      refine Entails.trans ?_ (hres_post (.error .invalidProtobufEncoding) pa sa hres.symm hpa hsa)
      sep_rw [pack_err_sret m.Block sretPtr hsret56 mid24 sc16 hmid24 hsc16]
      dsimp only [roPts]; rw [cst16_off3e0_bytes_eq]; sep_perm
    -- Shared B33: free pubKey + privKey Vecs, then B37
    have hErr33 : ∀ (errBox : BitVec 64) (st : PreKeyRecordStructure) (pa sa : Nat),
        PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding → physMin ≤ pa → slotsMin ≤ sa →
        IRReaches protoPreKeyDeserIR callees ab post 33 [.i64 errBox, .i64 sretPtr]
          (ptsToUninit sp0 48 ∗ RustVecU8Own m.Block (sp0 + 48#64) .full st.publicKey ∗
           RustVecU8Own m.Block (sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗
           ptsToUninit (sp0 + 100#64) 60 ∗ ptsToUninit sretPtr 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
      intro errBox st pa sa hres hpa hsa
      dsimp only [RustVecU8Own]
      ir_exists pubCap; ir_exists pubBuf; ir_pure_left hpubP
      ir_exists privCap; ir_exists privBuf; ir_pure_left hprivP
      have hjoin_all : ∀ (w48 : BitVec 64), (ptsToUninit sp0 48 ∗ ptsToU64 (sp0 + 48#64) .full w48 ∗
          ptsToU64 (sp0 + 56#64) .full pubBuf ∗ ptsToU64 (sp0 + 64#64) .full (BitVec.ofNat 64 st.publicKey.length) ∗
          ptsToU64 (sp0 + 72#64) .full (BitVec.ofNat 64 privCap) ∗ ptsToU64 (sp0 + 80#64) .full privBuf ∗
          ptsToU64 (sp0 + 88#64) .full (BitVec.ofNat 64 st.privateKey.length) ∗
          ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 60) ⊢ |==> ptsToUninit sp0 160 := fun w48 =>
        bupd_join_u (bupd_intro (ptsToUninit sp0 48))
          (bupd_join_u (bupd_u64 (sp0 + 48#64) w48)
          (bupd_join_u (bupd_u64 (sp0 + 56#64) pubBuf)
          (bupd_join_u (bupd_u64 (sp0 + 64#64) _)
          (bupd_join_u (bupd_u64 (sp0 + 72#64) _)
          (bupd_join_u (bupd_u64 (sp0 + 80#64) privBuf)
          (bupd_join_u (bupd_u64 (sp0 + 88#64) _)
          (bupd_join_u (bupd_u32 (sp0 + 96#64) st.id) (bupd_intro (ptsToUninit (sp0 + 100#64) 60)))))))))
      have hB35 : IRReaches protoPreKeyDeserIR callees ab post 35
          [.i64 (BitVec.ofNat 64 privCap), .i64 errBox, .i64 sretPtr, .i64 privBuf]
          (ptsToUninit sp0 160 ∗
           (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ m.Block privBuf privCap) ∗
           ptsToUninit sretPtr 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
        ir_enter; constructor <;> intro hc0
        · have hz := (ofNat64_eq_zero_iff (by omega)).mp hc0
          simp only [hz, ↓reduceIte]; exact IRReaches.conseq (by sep_perm) (hErr37 errBox pa sa hres hpa hsa)
        · have hnz : privCap ≠ 0 := fun h => Bool.eq_false_iff.mp hc0 ((ofNat64_eq_zero_iff (by omega)).mpr h)
          simp only [hnz, ↓reduceIte]
          ir_sep_rw [vec_buf_to_uninit m.Block privBuf privCap st.privateKey hprivP.2.1 hprivP.2.2.1]
          ir_enter
          refine wpOps_call0 (spec := abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block privBuf privCap pa sa m.freeStackNeed))
            (R := ptsToUninit sp0 160 ∗ ptsToUninit sretPtr 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo slicePtr dqSlice bs ∗ roPts)
            ⟨privBuf, privCap, pa, sa, rfl⟩
            (by ir_abi_simp; dsimp only [freeBlockNoRefundSpec]
                exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, hprivP.2.2.2.1⟩ Entails.rfl))) ?_
          ir_abi_simp; dsimp only [freeBlockNoRefundSpec]; ir_steps
          exact IRReaches.conseq (by sep_perm) (hErr37 errBox pa sa hres hpa hsa)
      have hp72 : ptsTo (sp0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privBuf) =
          (ptsToU64 (sp0 + 72#64) .full (BitVec.ofNat 64 privCap) ∗ ptsToU64 (sp0 + 80#64) .full privBuf) := by
        have h := ptsToU64_pair_eq (sp0 + 72#64) (BitVec.ofNat 64 privCap) privBuf
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
      have hpair_lo : word64OfBytesLE (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privBuf) 0 = BitVec.ofNat 64 privCap :=
        AtomSep.word64OfBytesLE_append_leBytes64_zero _ _
      have hpair_hi : word64OfBytesLE (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privBuf) 8 = privBuf := by
        rw [AtomSep.word64OfBytesLE_append_leBytes64_eight, show leBytes64 privBuf = leBytes64 privBuf ++ [] by simp,
            AtomSep.word64OfBytesLE_append_leBytes64_zero]
      refine IRReaches.conseq (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq hp72.symm]; sep_perm) ?_
      ir_enter; ir_steps; constructor <;> intro hc0
      · have hz := (ofNat64_eq_zero_iff (by omega)).mp hc0
        simp only [hz, ↓reduceIte]
        ir_sep_rw [Entails.of_eq hp72]; ir_sep_rw [hjoin_all 0#64]
        rw [hpair_lo, hpair_hi]
        exact IRReaches.conseq (by sep_perm) hB35
      · have hnz : pubCap ≠ 0 := fun h => Bool.eq_false_iff.mp hc0 ((ofNat64_eq_zero_iff (by omega)).mpr h)
        simp only [hnz, ↓reduceIte]
        ir_sep_rw [vec_buf_to_uninit m.Block pubBuf pubCap st.publicKey hpubP.2.1 hpubP.2.2.1]
        ir_enter; ir_steps
        refine wpOps_call0 (spec := abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block pubBuf pubCap pa sa m.freeStackNeed))
          (R := ptsToUninit sp0 48 ∗ ptsToU64 (sp0 + 48#64) .full (BitVec.ofNat 64 pubCap) ∗
            ptsToU64 (sp0 + 56#64) .full pubBuf ∗ ptsToU64 (sp0 + 64#64) .full (BitVec.ofNat 64 st.publicKey.length) ∗
            ptsTo (sp0 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privBuf) ∗
            ptsToU64 (sp0 + 88#64) .full (BitVec.ofNat 64 st.privateKey.length) ∗
            ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 60 ∗
            (if privCap = 0 then emp else ptsTo privBuf .full st.privateKey ∗ ptsToUninit (privBuf + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ m.Block privBuf privCap) ∗
            ptsToUninit sretPtr 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errBox ∗ ptsTo slicePtr dqSlice bs ∗ roPts)
          ⟨pubBuf, pubCap, pa, sa, rfl⟩
          (by ir_abi_simp; dsimp only [freeBlockNoRefundSpec]
              exact Entails.trans (by sep_perm)
                (sepConj_mono_left _ (sepPure_intro ⟨rfl, hpubP.2.2.2.1⟩ Entails.rfl))) ?_
        ir_abi_simp; dsimp only [freeBlockNoRefundSpec]; ir_steps
        ir_sep_rw [Entails.of_eq hp72]; ir_sep_rw [hjoin_all (BitVec.ofNat 64 pubCap)]
        rw [hpair_lo, hpair_hi]
        exact IRReaches.conseq (by sep_perm) hB35
    -- Shared B44: DecodeError::push + B33
    have hPush44 : ∀ (errBox msgPtr fieldPtr fieldLen : BitVec 64) (st : PreKeyRecordStructure) (pa sa : Nat),
        PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding →
        physMin + 2200000 ≤ pa → slotsMin + 36 ≤ sa →
        IRReaches protoPreKeyDeserIR callees ab post 44 [.i64 msgPtr, .i64 21#64, .i64 fieldPtr, .i64 fieldLen, .i64 sretPtr]
          (ptsToUninit sp0 48 ∗ RustVecU8Own m.Block (sp0 + 48#64) .full st.publicKey ∗
           RustVecU8Own m.Block (sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗
           ptsToUninit (sp0 + 100#64) 12 ∗ ptsToU64 (sp0 + 112#64) .full errBox ∗ ptsToUninit (sp0 + 120#64) 40 ∗
           ProstDecodeErr0Own m.Block errBox ∗ ptsToUninit sretPtr 56 ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
      intro errBox msgPtr fieldPtr fieldLen st pa sa hres hpa hsa
      obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts (by omega : 2200000 ≤ pa) (by omega : 36 ≤ sa)
      dsimp only [ProstDecodeErr0Own]; ir_exists kindBytes; ir_pure_left hkind
      let entry : ProstStackEntry := ⟨msgPtr, 21#64, fieldPtr, fieldLen⟩
      ir_enter
      refine wpOps_call0 (spec := abiCallSpec 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block (sp0 + 112#64) .full errBox kindBytes 0 [] entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)))
        (R := ptsToUninit sp0 48 ∗ RustVecU8Own m.Block (sp0 + 48#64) .full st.publicKey ∗
          RustVecU8Own m.Block (sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗
          ptsToUninit (sp0 + 100#64) 12 ∗ ptsToUninit (sp0 + 120#64) 40 ∗
          ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ roPts)
        ⟨sp0 + 112#64, errBox, kindBytes, entry, pa, sa, rfl⟩
        (by ir_abi_simp; dsimp only [prostDecodeErrorPushCallSpec]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩ Entails.rfl))) ?_
      ir_abi_simp; dsimp only [prostDecodeErrorPushCallSpec]
      ir_steps
      have hforget : (ptsToUninit (sp0 + 100#64) 12 ∗ ptsToU64 (sp0 + 112#64) .full errBox ∗ ptsToUninit (sp0 + 120#64) 40) ⊢
          |==> ptsToUninit (sp0 + 100#64) 60 :=
        bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 12))
          (bupd_join_u (bupd_u64 (sp0 + 112#64) _) (bupd_intro (ptsToUninit (sp0 + 120#64) 40)))
      ir_sep_rw [hforget]
      refine IRReaches.conseq ?_ (hErr33 errBox st (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa) hres (by omega) (by omega))
      sep_rw [prostDecodeErrInner_to_box4 m.Block errBox [entry] hkind (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)]
      sep_perm
    -- Shared B32: DecodeError::from + B33
    have hFrom32 : ∀ (k : Nat) (pad40 : List (BitVec 8)) (st : PreKeyRecordStructure) (pa sa : Nat),
        PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding → k < 11 → pad40.length = 40 →
        physMin + 2200000 ≤ pa → slotsMin + 36 ≤ sa →
        IRReaches protoPreKeyDeserIR callees ab post 32 [.i64 sretPtr]
          (ptsToUninit sp0 48 ∗ RustVecU8Own m.Block (sp0 + 48#64) .full st.publicKey ∗
           RustVecU8Own m.Block (sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗
           ptsToUninit (sp0 + 100#64) 12 ∗ ptsTo (sp0 + 112#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40) ∗
           ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ roPts) tpost := by
      intro k pad40 st pa sa hres hk11 hpad40 hpa hsa
      have hc72 := prostCost72_bounds
      let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
      have hkind_no : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
      have hkind_len : kindBs.length = 48 := by simp [kindBs, hpad40]
      ir_enter
      refine wpOps_call1 (spec := abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block (sp0 + 112#64) .full kindBs pa sa (32 + m.mallocStackNeed)))
        (R := ptsToUninit sp0 48 ∗ RustVecU8Own m.Block (sp0 + 48#64) .full st.publicKey ∗
          RustVecU8Own m.Block (sp0 + 72#64) .full st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗
          ptsToUninit (sp0 + 100#64) 12 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ roPts)
        ⟨sp0 + 112#64, kindBs, pa, sa, rfl⟩
        (by ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, sp0_off_bd hsp0_208 (by decide), hkind_len, by omega, by omega⟩ Entails.rfl)))
        fun errBox => ?_
      ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]; ir_steps
      have hforget : (ptsToUninit (sp0 + 100#64) 12 ∗ ptsTo (sp0 + 112#64) .full kindBs) ⊢ |==> ptsToUninit (sp0 + 100#64) 60 :=
        bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 12)) (bupd_u (a := sp0 + 112#64) hkind_len)
      ir_sep_rw [hforget]
      refine IRReaches.conseq ?_ (hErr33 errBox st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hres (by omega) (by omega))
      sep_rw [prostDecodeErrInner_to_box4 m.Block errBox (c := 0) [] hkind_no (by decide)]; sep_perm
    let LoopInv (st : PreKeyRecordStructure) (s : B.State) (curBs : List (BitVec 8)) : SepProp :=
      ptsToUninit sp0 32 ∗
      ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
      B.Field1Own (sp0 + 48#64) s st.publicKey ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗
      ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗
      ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ B.Heap s ∗ roPts
    have hcur_forget' : ∀ (curPtr : BitVec 64) (curBs : List (BitVec 8)),
        (ptsToUninit sp0 32 ∗ ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) curPtr curBs ∗
         ptsToUninit (sp0 + 100#64) 4) ⊢ |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 12) := by
      intro curPtr curBs; unfold ProstBufCursorOwn
      rw [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by bv_omega]
      have hdrop : (⌜(sp0 + 104#64).toNat + 8 ≤ 2 ^ 64 ∧ (sp0 + 32#64).toNat + 16 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToU64 (sp0 + 32#64) .full curPtr ∗
          ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
          (ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToU64 (sp0 + 32#64) .full curPtr ∗
           ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length)) :=
        pure_sepConj_elim_left fun _ => Entails.rfl
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdrop))
        (Entails.trans (by sep_perm)
          (VDec.IR.bupd_sepConj_mono
            (bupd_join_u (bupd_intro (ptsToUninit sp0 32))
              (bupd_join_u (bupd_u64 (sp0 + 32#64) curPtr) (bupd_u64 (sp0 + 40#64) (BitVec.ofNat 64 curBs.length))))
            (bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_u64 (sp0 + 104#64) (sp0 + 32#64)))))
    have hcur_forget_err : (ptsToUninit sp0 32 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗
        ptsToUninit (sp0 + 32#64) 16 ∗ ptsToUninit (sp0 + 100#64) 4) ⊢
        |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 12) :=
      Entails.trans (by sep_perm) (VDec.IR.bupd_sepConj_mono
        (bupd_join_u (bupd_intro (ptsToUninit sp0 32)) (bupd_intro (ptsToUninit (sp0 + 32#64) 16)))
        (bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_u64 (sp0 + 104#64) (sp0 + 32#64))))
    -- Main loop by strong induction on curBs.length
    have hLoop : ∀ (n : Nat) (curBs : List (BitVec 8)) (st : PreKeyRecordStructure) (s : B.State),
        curBs.length = n → 1 ≤ curBs.length → curBs.length ≤ bs.length →
        curBs = bs.drop (bs.length - curBs.length) → B.Inv s curBs.length →
        PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs) →
        IRReaches protoPreKeyDeserIR callees ab post 4
          [.i64 (sp0 + 32#64), .i64 (BitVec.ofNat 64 curBs.length), .i64 (sp0 + 40#64), .i64 sretPtr]
          (LoopInv st s curBs) tpost := by
      intro n
      refine Nat.strongRecOn n fun klen ih curBs st s hlen hpos hle hd hinv hres => ?_
      -- Post-merge B3 check (empty -> B38 -> B27; non-empty -> ih)
      have hB3 : ∀ (nextBs : List (BitVec 8)) (st' : PreKeyRecordStructure) (s' : B.State),
          nextBs.length < curBs.length → nextBs = bs.drop (bs.length - nextBs.length) → B.Inv s' nextBs.length →
          PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs) →
          IRReaches protoPreKeyDeserIR callees ab post 3 [.i64 sretPtr] (LoopInv st' s' nextBs) tpost := by
        intro nextBs st' s' hlt hd' hinv' hres'
        dsimp only [LoopInv, ProstBufCursorOwn]
        ir_pure_left ⟨hc104, hc32, hcData⟩
        ir_enter; ir_steps
        constructor <;> intro h0
        · have hz := (ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp h0
          have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hz
          subst hnil
          have hres_ok : PreKeyRecord.deserialize bs = .ok ⟨st'⟩ := by simpa [decodeFieldsLoop, pkrResOfLoop] using hres'
          -- B38: unpack B.Field1Own, B.Field2Own, B.Heap -> RustVecU8Own + m.Heap
          ir_sep_apply (B.field1_to_own (sp0 + 48#64) s' st'.publicKey)
          ir_sep_apply (B.field2_to_own (sp0 + 72#64) s' st'.privateKey)
          ir_sep_apply (B.exit_ok_heap s' hinv')
          ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
          dsimp only [RustVecU8Own]
          ir_exists privCap; ir_exists privBuf; ir_pure_left hprivP
          ir_exists pubCap; ir_exists pubBuf; ir_pure_left hpubP
          refine IRReaches.materialize_uninit_pre (sp0 + 100#64) 4 (by sep_perm) fun pad4 hpad4 => ?_
          have hp48 : ptsTo (sp0 + 48#64) .full (leBytes64 (BitVec.ofNat 64 pubCap) ++ leBytes64 pubBuf) =
              (ptsToU64 (sp0 + 48#64) .full (BitVec.ofNat 64 pubCap) ∗ ptsToU64 (sp0 + 56#64) .full pubBuf) := by
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (sp0 + 48#64) (BitVec.ofNat 64 pubCap) pubBuf
          have hp64 : ptsTo (sp0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 st'.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) =
              (ptsToU64 (sp0 + 64#64) .full (BitVec.ofNat 64 st'.publicKey.length) ∗ ptsToU64 (sp0 + 72#64) .full (BitVec.ofNat 64 privCap)) := by
            simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (sp0 + 64#64) (BitVec.ofNat 64 st'.publicKey.length) (BitVec.ofNat 64 privCap)
          have hp88 : (ptsToU64 (sp0 + 88#64) .full (BitVec.ofNat 64 st'.privateKey.length) ∗
              ptsToU32 (sp0 + 96#64) .full st'.id ∗ ptsTo (sp0 + 100#64) .full pad4) =
              ptsTo (sp0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 st'.privateKey.length) ++ leBytes32 st'.id ++ pad4) := by
            dsimp only [ptsToU64, ptsToU32]
            have h1 := ptsTo_append (addr := sp0 + 88#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 st'.privateKey.length) ++ leBytes32 st'.id) (bs2 := pad4) (by simp [hpad4])
            have h2 := ptsTo_append (addr := sp0 + 88#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 st'.privateKey.length)) (bs2 := leBytes32 st'.id) (by simp)
            rw [h1, h2]
            simp only [AtomSep.length_leBytes64, AtomSep.length_leBytes32, List.length_append, sepConj_assoc]
            rw [show sp0 + 88#64 + BitVec.ofNat 64 (8 + 4) = sp0 + 100#64 by bv_omega,
                show sp0 + 88#64 + BitVec.ofNat 64 8 = sp0 + 96#64 by bv_omega]
          have hsp32 : ptsToUninit sp0 32 = (ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 16#64) 16) := uninit_split2 (m := 16) (n := 16)
          refine IRReaches.conseq (by
            rw [hsp32]; simp only [BitVec.add_assoc, show (48 : BitVec 64) + 8#64 = 56#64 by decide,
              show (48 : BitVec 64) + 16#64 = 64#64 by decide, show (72 : BitVec 64) + 8#64 = 80#64 by decide,
              show (72 : BitVec 64) + 16#64 = 88#64 by decide]
            sep_rw [Entails.of_eq hp48.symm]; sep_rw [Entails.of_eq hp64.symm]; sep_rw [Entails.of_eq hp88]; sep_perm) ?_
          ir_enter; ir_steps
          have hlo := AtomSep.word64OfBytesLE_append_leBytes64_zero (BitVec.ofNat 64 pubCap) (leBytes64 pubBuf)
          have hhi : word64OfBytesLE (leBytes64 (BitVec.ofNat 64 pubCap) ++ leBytes64 pubBuf) 8 = pubBuf := by
            rw [AtomSep.word64OfBytesLE_append_leBytes64_eight, show leBytes64 pubBuf = leBytes64 pubBuf ++ [] by simp,
                AtomSep.word64OfBytesLE_append_leBytes64_zero]
          rw [hlo, hhi, ne_cap_add1 hpubP.2.2.1]
          refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [le128_roundtrip (by simp [hpad4])]
          have hj128 : (ptsTo (sp0 + 32#64) .full (leBytes64 (slicePtr + BitVec.ofNat 64 (bs.length - 0))) ∗
              ptsTo (sp0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
              ptsTo (sp0 + 48#64) .full (leBytes64 (BitVec.ofNat 64 pubCap) ++ leBytes64 pubBuf) ∗
              ptsTo (sp0 + 64#64) .full (leBytes64 (BitVec.ofNat 64 st'.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 privCap)) ∗
              ptsToU64 (sp0 + 80#64) .full privBuf ∗
              ptsTo (sp0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 st'.privateKey.length) ++ leBytes32 st'.id ++ pad4) ∗
              ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToUninit (sp0 + 112#64) 48) ⊢
              |==> ptsToUninit (sp0 + 32#64) 128 :=
            bupd_join_u (bupd_u (a := sp0 + 32#64) (n := 8) (by simp))
              (bupd_join_u (bupd_u (a := sp0 + 40#64) (n := 8) (by simp))
                (bupd_join_u (bupd_u (a := sp0 + 48#64) (n := 16) (by simp))
                  (bupd_join_u (bupd_u (a := sp0 + 64#64) (n := 16) (by simp))
                    (bupd_join_u (bupd_u64 (sp0 + 80#64) privBuf)
                      (bupd_join_u (bupd_u (a := sp0 + 88#64) (bs := leBytes64 (BitVec.ofNat 64 st'.privateKey.length) ++ leBytes32 st'.id ++ pad4) (n := 16) (by simp [hpad4]))
                        (bupd_join_u (bupd_u64 (sp0 + 104#64) (sp0 + 32#64)) (bupd_intro (ptsToUninit (sp0 + 112#64) 48))))))))
          ir_sep_rw [hj128]
          refine IRReaches.conseq ?_ (hOk27 st' pubCap privCap pubBuf privBuf pad4 pa sa hres_ok hpa hsa hpad4 hpubP.2 hprivP.2)
          sep_perm
        · have hnz : 1 ≤ nextBs.length := by
            have : nextBs.length ≠ 0 := fun h => Bool.eq_false_iff.mp h0 ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mpr h)
            omega
          rw [show sp0 + 32#64 + 8#64 = sp0 + 40#64 by bv_omega]
          refine IRReaches.conseq ?_ (ih nextBs.length (by omega) nextBs st' s' rfl hnz (by omega) hd' hinv' hres')
          dsimp only [LoopInv]
          sep_rw [pkr_cur_pack sp0 _ nextBs hc104 hc32 hcData]
          sep_perm
      -- B12: key dispatch (key : BitVec 64, after consuming key bytes so cursor holds restBs)
      have hB12 : ∀ (key : BitVec 64) (restBs : List (BitVec 8)),
          decodeVarint curBs = some (key, restBs) →
          IRReaches protoPreKeyDeserIR callees ab post 12 [.i64 key, .i64 sretPtr] (LoopInv st s restBs) tpost := by
        intro key restBs hdec
        have hdrop_rest : restBs = bs.drop (bs.length - restBs.length) ∧ restBs.length < curBs.length := by
          obtain ⟨k, hk1, hk2, hdrop⟩ := decodeVarintAux_suffix curBs 0 0 key restBs hdec
          have hlen_r : restBs.length = curBs.length - k := by rw [hdrop, List.length_drop]
          have hdrop' : restBs = curBs.drop (curBs.length - restBs.length) := by
            rw [hdrop, List.length_drop]; congr 1; omega
          exact ⟨(drop_chain hle hd (by omega) hdrop').2, by omega⟩
        have hcur_ne : curBs ≠ [] := fun h => by simp [h] at hpos
        have hsplit_r := ptsTo_split_at_drop (dq := dqSlice) hs_bd (by omega : restBs.length ≤ bs.length) hdrop_rest.1
        ir_enter; constructor <;> intro hhi
        · -- key >= 2^32 -> B28 -> B31 -> B32
          have hge32 : 2 ^ 32 ≤ key.toNat := key_hi32_iff.mp (by simpa [ubfm64_lsr32_eq] using hhi)
          have hdk_none := decodeKey_of_ge32 hdec hge32
          have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
            rw [hres, decodeLoop_step_key_none PreKeyRecordStructure.mergeField hcur_ne hdk_none]; rfl
          dsimp only [LoopInv]
          ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
          ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
          ir_sep_apply (B.exit_err_heap s curBs.length hpos hinv)
          ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
          ir_sep_rw [hcur_forget' (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) restBs]
          have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 8 ∗ ptsToUninit (sp0 + 128#64) 32) := by
            rw [show ptsToUninit (sp0 + 112#64) 48 = ptsToUninit (sp0 + 112#64) (160 - 112) from rfl,
              uninit_split sp0 112 8 160 (by decide) hsp0_160, uninit_split sp0 120 8 160 (by decide) hsp0_160]
          refine IRReaches.materialize_uninit_pre (sp0 + 128#64) 32 (by sep_rw [Entails.of_eq h112_sp]; sep_perm) fun pad32 hpad32 => ?_
          ir_enter; ir_steps
          ir_enter; ir_steps
          refine IRReaches.conseq ?_ (hFrom32 4 (leBytes64 key ++ pad32) st pa sa hres_err (by decide) (by simp [hpad32]) hpa hsa)
          have hpack : (ptsToU64 (sp0 + 112#64) .full (speTagBaseWord + BitVec.ofNat 64 4) ∗
              ptsToU64 (sp0 + 120#64) .full key ∗ ptsTo (sp0 + 128#64) .full pad32) =
              ptsTo (sp0 + 112#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 4) ++ (leBytes64 key ++ pad32)) := by
            rw [← sepConj_assoc, show sp0 + 120#64 = sp0 + 112#64 + 8#64 by bv_omega,
                show sp0 + 128#64 = sp0 + 112#64 + 16#64 by bv_omega,
                ← ptsToU64_pair_eq (sp0 + 112#64) _ key]
            exact pack_err_kind48_pair (sp0 + 112#64) _ key pad32 hpad32
          rw [show (4#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 4 by decide]
          sep_rw [Entails.of_eq hpack]; sep_perm
        · have hlt32 : key.toNat < 2 ^ 32 := by
            by_contra hge; exact Bool.eq_false_iff.mp hhi (by simpa [ubfm64_lsr32_eq] using key_hi32_iff.mpr (by omega))
          ir_enter; rw [fuse_sub_CS]; constructor <;> intro hwt_ge
          · -- wt >= 6 -> B29 -> B32
            have hge6 : 6#64 ≤ (key &&& 7#64) := decide_eq_true_eq.mp hwt_ge
            have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
              rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 hge6
            have hdk_none := decodeKey_of_wt_none hdec hlt32 hwt_none
            have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
              rw [hres, decodeLoop_step_key_none PreKeyRecordStructure.mergeField hcur_ne hdk_none]; rfl
            dsimp only [LoopInv]
            ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
            ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
            ir_sep_apply (B.exit_err_heap s curBs.length hpos hinv)
            ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
            ir_sep_rw [hcur_forget' (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) restBs]
            have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 16 ∗ ptsToUninit (sp0 + 128#64) 32) :=
              uninit_split2 (m := 16) (n := 32)
            refine IRReaches.materialize_uninit_pre (sp0 + 128#64) 32 (by sep_rw [Entails.of_eq h112_sp]; sep_perm) fun pad32 hpad32 => ?_
            ir_enter; ir_steps
            refine IRReaches.conseq ?_ (hFrom32 3 (leBytes64 (key &&& 7#64) ++ pad32) st pa sa hres_err (by decide) (by simp [hpad32]) hpa hsa)
            rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 3 by decide,
                show sp0 + 128#64 = sp0 + 112#64 + 16#64 by bv_omega]
            sep_rw [Entails.of_eq (ptsToU64_pair_eq (sp0 + 112#64) (speTagBaseWord + BitVec.ofNat 64 3) (key &&& 7#64)).symm]
            sep_rw [Entails.of_eq (pack_err_kind48_pair (sp0 + 112#64) (speTagBaseWord + BitVec.ofNat 64 3) (key &&& 7#64) pad32 hpad32)]
            sep_perm
          · have hlt6 : (key &&& 7#64) < 6#64 := by
              have hnot := decide_eq_false_iff_not.mp hwt_ge
              simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hnot ⊢; omega
            obtain ⟨wt, hwt_some0, hwt_eq⟩ := wireType_ofNat_of_lt6 hlt6
            have hwt_some : WireType.ofNat? (key.toNat % 8) = some wt := by rwa [← key_and7_toNat]
            ir_enter; constructor <;> intro htag0
            · -- tag = 0 -> B30 -> B31 -> B32
              have ht0 : key.toNat / 8 = 0 := by
                have heq : (key.truncate 32) >>> 3 = 0#32 := by simpa [beq_iff_eq, ubfm32_lsr3_eq] using htag0
                have htn := congrArg BitVec.toNat heq
                rw [lsr_w_3_toNat hlt32] at htn; exact htn
              have hdk_none := decodeKey_of_tag0 hdec hlt32 hwt_some (by omega)
              have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                rw [hres, decodeLoop_step_key_none PreKeyRecordStructure.mergeField hcur_ne hdk_none]; rfl
              dsimp only [LoopInv]
              ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
              ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
              ir_sep_apply (B.exit_err_heap s curBs.length hpos hinv)
              ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
              ir_sep_rw [hcur_forget' (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) restBs]
              have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 40) :=
                uninit_split2 (m := 8) (n := 40)
              refine IRReaches.materialize_uninit_pre (sp0 + 120#64) 40 (by sep_rw [Entails.of_eq h112_sp]; sep_perm) fun pad40 hpad40 => ?_
              ir_enter; ir_enter; ir_steps
              refine IRReaches.conseq ?_ (hFrom32 5 pad40 st pa sa hres_err (by decide) hpad40 hpa hsa)
              rw [show ((4#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64) ||| 1#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 5 by decide]
              sep_rw [Entails.of_eq (pack_err_kind48 (sp0 + 112#64) (speTagBaseWord + BitVec.ofNat 64 5) pad40 hpad40)]
              sep_perm
            · -- Valid key (tag > 0, wt < 6) -> dispatch B15 (tag 3), B16 (tag 2), B17 (tag 1 vs skip)
              let tag32 : BitVec 32 := (key.truncate 32) >>> 3
              have htag_nat : tag32.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
              have htag_pos : ¬ key.toNat / 8 < 1 := by
                have hne : tag32 ≠ 0#32 := fun h => by simp [tag32, h] at htag0
                intro hlt1; exact hne (BitVec.eq_of_toNat_eq (by rw [htag_nat]; change _ = 0; omega))
              have hdk_some := decodeKey_of_valid (tag := key.toNat / 8) hdec hlt32 hwt_some htag_pos rfl
              have hstep_eq := decodeLoop_step_key_some (st := st) PreKeyRecordStructure.mergeField (fun _ _ _ _ _ _ h => (pkr_mergeField_some_suffix h).1) hdk_some
              have hwt_trunc8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))).truncate 8 = BitVec.ofNat 8 wt.toNat := by
                rw [hwt_eq]; cases wt <;> decide
              -- B15: tag == 3 (privateKey)?
              ir_enter; rw [fuse_sub_EQ, trunc32_ze64]; constructor <;> intro ht3
              · have ht3_eq : tag32.toNat = 3 := by
                  have := (bv32_eq_ofNat_iff tag32 3 (by decide)).mp (by simpa [beq_iff_eq] using ht3); exact this
                have hmf_eq : PreKeyRecordStructure.mergeField st (key.toNat / 8) wt restBs =
                    (mergeBytes wt restBs).map fun (v, r) => ({ st with privateKey := v }, r) := by
                  rw [← htag_nat, ht3_eq]; rfl
                -- B20: bytes_merge_2 on privateKey (sp0 + 72)
                dsimp only [LoopInv]; ir_enter
                refine wpOps_call1 (spec := abiCallSpec 3 1 (pkrBytesMergeSpec m.Heap m.Block B.Field2Own B.Field1Own B.Heap B.Inv mcs physMin slotsMin wt (sp0 + 72#64) (sp0 + 104#64) (sp0 + 32#64) (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) dqSlice st.privateKey restBs s))
                  (R := ptsToUninit sp0 32 ∗ B.Field1Own (sp0 + 48#64) s st.publicKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - restBs.length)) ∗ roPts)
                  (Or.inr ⟨s, curBs.length, wt, sp0 + 72#64, sp0 + 104#64, sp0 + 32#64, slicePtr + BitVec.ofNat 64 (bs.length - restBs.length), st.privateKey, restBs, by omega, by have := hdrop_rest.2; omega, hinv, rfl⟩)
                  (by ir_abi_simp; dsimp only [pkrBytesMergeSpec]; rw [hsplit_r]
                      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨by simpa using hwt_trunc8, rfl, rfl⟩ Entails.rfl)))
                  fun rv => ?_
                ir_abi_simp; dsimp only [pkrBytesMergeSpec]
                cases hmb : mergeBytes wt restBs with
                | some p =>
                  obtain ⟨valBs, nextBs⟩ := p; dsimp only
                  ir_exists s'; ir_pure_left ⟨hrv0, hinv', hoth⟩; subst rv; ir_steps
                  obtain ⟨_, hnext_lt, hnext_drop⟩ := mergeBytes_some_suffix hmb
                  have hnext_d : nextBs = bs.drop (bs.length - nextBs.length) :=
                    (drop_chain (by omega) hdrop_rest.1 (by omega) hnext_drop).2
                  have hres' : PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length { st with privateKey := valBs } nextBs) := by
                    rw [hres, hstep_eq, hmf_eq, hmb]; rfl
                  refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  refine IRReaches.conseq ?_ (hB3 nextBs { st with privateKey := valBs } s' (by have := hdrop_rest.2; omega) hnext_d hinv' hres')
                  dsimp only [LoopInv]; rw [← hoth (sp0 + 48#64) st.publicKey, hsplit_r, cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by have := hdrop_rest.2; omega) (by omega)]; sep_perm
                | none =>
                  dsimp only; ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
                  have hnz_err := prostDecodeErr0Own_peek_nz m.Block rv
                  ir_sep_apply hnz_err; ir_pure_left hrv_ne; ir_steps
                  have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                    rw [hres, hstep_eq, hmf_eq, hmb]; rfl
                  have hrv_ne0 : rv ≠ 0#64 := hrv_ne
                  rw [beq_eq_false_iff_ne.mpr hrv_ne0]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  -- B21 -> B41 -> B44
                  have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 40) := uninit_split2 (m := 8) (n := 40)
                  ir_sep_rw [Entails.of_eq h112_sp]
                  ir_enter; ir_enter; ir_steps
                  ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
                  ir_sep_rw [hcur_forget_err]
                  refine IRReaches.conseq (by rw [hsplit_r]; sep_perm) (hPush44 rv _ _ 11#64 st pa sa hres_err hpa hsa)
              · -- B16: tag == 2 (publicKey)?
                have ht3_ne : tag32.toNat ≠ 3 := fun h => Bool.eq_false_iff.mp ht3 (by simpa [beq_iff_eq] using (bv32_eq_ofNat_iff tag32 3 (by decide)).mpr h)
                ir_enter; rw [fuse_sub_EQ, trunc32_ze64]; constructor <;> intro ht2
                · have ht2_eq : tag32.toNat = 2 := by
                    have := (bv32_eq_ofNat_iff tag32 2 (by decide)).mp (by simpa [beq_iff_eq] using ht2); exact this
                  have hmf_eq : PreKeyRecordStructure.mergeField st (key.toNat / 8) wt restBs =
                      (mergeBytes wt restBs).map fun (v, r) => ({ st with publicKey := v }, r) := by
                    rw [← htag_nat, ht2_eq]; rfl
                  -- B2: bytes_merge_1 on publicKey (sp0 + 48)
                  dsimp only [LoopInv]; ir_enter
                  refine wpOps_call1 (spec := abiCallSpec 3 1 (pkrBytesMergeSpec m.Heap m.Block B.Field1Own B.Field2Own B.Heap B.Inv mcs physMin slotsMin wt (sp0 + 48#64) (sp0 + 104#64) (sp0 + 32#64) (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) dqSlice st.publicKey restBs s))
                    (R := ptsToUninit sp0 32 ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - restBs.length)) ∗ roPts)
                    (Or.inl ⟨s, curBs.length, wt, sp0 + 48#64, sp0 + 104#64, sp0 + 32#64, slicePtr + BitVec.ofNat 64 (bs.length - restBs.length), st.publicKey, restBs, by omega, by have := hdrop_rest.2; omega, hinv, rfl⟩)
                    (by ir_abi_simp; dsimp only [pkrBytesMergeSpec]; rw [hsplit_r]
                        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨by simpa using hwt_trunc8, rfl, rfl⟩ Entails.rfl)))
                    fun rv => ?_
                  ir_abi_simp; dsimp only [pkrBytesMergeSpec]
                  cases hmb : mergeBytes wt restBs with
                  | some p =>
                    obtain ⟨valBs, nextBs⟩ := p; dsimp only
                    ir_exists s'; ir_pure_left ⟨hrv0, hinv', hoth⟩; subst rv; ir_steps
                    obtain ⟨_, hnext_lt, hnext_drop⟩ := mergeBytes_some_suffix hmb
                    have hnext_d : nextBs = bs.drop (bs.length - nextBs.length) :=
                      (drop_chain (by omega) hdrop_rest.1 (by omega) hnext_drop).2
                    have hres' : PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length { st with publicKey := valBs } nextBs) := by
                      rw [hres, hstep_eq, hmf_eq, hmb]; rfl
                    refine ⟨Bool.noConfusion, fun _ => ?_⟩
                    refine IRReaches.conseq ?_ (hB3 nextBs { st with publicKey := valBs } s' (by have := hdrop_rest.2; omega) hnext_d hinv' hres')
                    dsimp only [LoopInv]; rw [← hoth (sp0 + 72#64) st.privateKey, hsplit_r, cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by have := hdrop_rest.2; omega) (by omega)]; sep_perm
                  | none =>
                    dsimp only; ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
                    have hnz_err := prostDecodeErr0Own_peek_nz m.Block rv
                    ir_sep_apply hnz_err; ir_pure_left hrv_ne; ir_steps
                    have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                      rw [hres, hstep_eq, hmf_eq, hmb]; rfl
                    have hrv_ne0 : rv ≠ 0#64 := hrv_ne
                    rw [bne_iff_ne.mpr hrv_ne0]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                    -- B43 -> B44
                    have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 40) := uninit_split2 (m := 8) (n := 40)
                    ir_sep_rw [Entails.of_eq h112_sp]
                    ir_enter; ir_steps
                    ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
                    ir_sep_rw [hcur_forget_err]
                    refine IRReaches.conseq (by rw [hsplit_r]; sep_perm) (hPush44 rv _ _ 10#64 st pa sa hres_err hpa hsa)
                · -- B17: tag == 1 (id) vs skip_field
                  have ht2_ne : tag32.toNat ≠ 2 := fun h => Bool.eq_false_iff.mp ht2 (by simpa [beq_iff_eq] using (bv32_eq_ofNat_iff tag32 2 (by decide)).mpr h)
                  ir_enter; rw [fuse_sub_NE, trunc32_ze64]; constructor <;> intro ht1_ne
                  · -- tag != 1 -> B22: skip_field
                    have ht1_n : tag32.toNat ≠ 1 := fun h => (bne_iff_ne.mp ht1_ne) ((bv32_eq_ofNat_iff tag32 1 (by decide)).mpr h)
                    have hmf_eq : PreKeyRecordStructure.mergeField st (key.toNat / 8) wt restBs =
                        (skipField (2 * restBs.length + 2) 100 tag32.toNat wt restBs).map fun r => (st, r) := by
                      rw [← htag_nat]; unfold PreKeyRecordStructure.mergeField skipUnknown
                      split <;> first | omega | rfl
                    dsimp only [LoopInv]; ir_enter
                    refine wpOps_call1 (spec := abiCallSpec 4 1 (pkrSkipFieldSpec m.Heap m.Block B.Heap mcs physMin slotsMin wt tag32 (sp0 + 104#64) (sp0 + 32#64) (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) dqSlice restBs s))
                      (R := ptsToUninit sp0 32 ∗ B.Field1Own (sp0 + 48#64) s st.publicKey ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - restBs.length)) ∗ roPts)
                      ⟨s, curBs.length, wt, tag32, sp0 + 104#64, sp0 + 32#64, slicePtr + BitVec.ofNat 64 (bs.length - restBs.length), restBs, by omega, by have := hdrop_rest.2; omega, hinv, rfl⟩
                      (by ir_abi_simp; dsimp only [pkrSkipFieldSpec]; rw [hsplit_r]
                          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨by simpa using hwt_trunc8, by
                            dsimp only [tag32]; apply BitVec.eq_of_getLsbD_eq; intro i hi
                            simp [BitVec.truncate, BitVec.zeroExtend, hi, show 3 + i < 64 by omega], rfl, rfl⟩ Entails.rfl)))
                      fun rv => ?_
                    ir_abi_simp; dsimp only [pkrSkipFieldSpec]
                    cases hsk : skipField (2 * restBs.length + 2) 100 tag32.toNat wt restBs with
                    | some nextBs =>
                      dsimp only; ir_pure_left hrv0; subst rv; ir_steps
                      obtain ⟨hnext_le, hnext_drop⟩ := skipField_some_suffix _ _ _ _ _ _ hsk
                      have hnext_d : nextBs = bs.drop (bs.length - nextBs.length) :=
                        (drop_chain (by omega) hdrop_rest.1 (by omega) hnext_drop).2
                      have hres' : PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st nextBs) := by
                        rw [hres, hstep_eq, hmf_eq, hsk]; rfl
                      refine ⟨fun _ => ?_, Bool.noConfusion⟩
                      refine IRReaches.conseq ?_ (hB3 nextBs st s (by have := hdrop_rest.2; omega) hnext_d (B.inv_shrink hinv (by have := hdrop_rest.2; omega)) hres')
                      dsimp only [LoopInv]; rw [hsplit_r, cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by have := hdrop_rest.2; omega) hnext_le]; sep_perm
                    | none =>
                      dsimp only; ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
                      have hnz_err := prostDecodeErr0Own_peek_nz m.Block rv
                      ir_sep_apply hnz_err; ir_pure_left hrv_ne; ir_steps
                      have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                        rw [hres, hstep_eq, hmf_eq, hsk]; rfl
                      have hrv_ne0 : rv ≠ 0#64 := hrv_ne
                      rw [beq_eq_false_iff_ne.mpr hrv_ne0]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                      ir_enter
                      ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
                      ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
                      ir_sep_apply (prostDecodeErr0Own_to_box4 m.Block rv)
                      ir_sep_rw [hcur_forget_err]
                      refine IRReaches.conseq ?_ (hErr33 rv st pa sa hres_err hpa hsa)
                      rw [hsplit_r, show ptsToUninit (sp0 + 100#64) 60 = ptsToUninit (sp0 + 100#64) 12 ∗ ptsToUninit (sp0 + 112#64) 48 by
                        rw [ptsToUninit_add (addr := sp0 + 100#64) (m := 12) (n := 48) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
                      sep_perm
                  · -- tag == 1 -> B18: int32_merge on id (sp0 + 96)
                    have ht1_eq : tag32.toNat = 1 := by
                      have heq : tag32 = 1#32 := by simpa [bne_eq_false_iff_eq] using ht1_ne
                      exact (bv32_eq_ofNat_iff tag32 1 (by decide)).mp heq
                    have hmf_eq : PreKeyRecordStructure.mergeField st (key.toNat / 8) wt restBs =
                        (mergeVarintField wt restBs).map fun (v, r) => ({ st with id := v.truncate 32 }, r) := by
                      rw [← htag_nat, ht1_eq]; unfold PreKeyRecordStructure.mergeField
                      rw [← mergeVarintField_eq_mergeUint32]; cases mergeVarintField wt restBs <;> rfl
                    dsimp only [LoopInv]; ir_enter
                    refine wpOps_call1 (spec := abiCallSpec 3 1 (pkrInt32MergeSpec m.Heap m.Block B.Heap mcs physMin slotsMin wt (sp0 + 96#64) (sp0 + 104#64) (sp0 + 32#64) (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) dqSlice st.id restBs s))
                      (R := ptsToUninit sp0 32 ∗ B.Field1Own (sp0 + 48#64) s st.publicKey ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - restBs.length)) ∗ roPts)
                      ⟨s, curBs.length, wt, sp0 + 96#64, sp0 + 104#64, sp0 + 32#64, slicePtr + BitVec.ofNat 64 (bs.length - restBs.length), st.id, restBs, by omega, by have := hdrop_rest.2; omega, hinv, rfl⟩
                      (by ir_abi_simp; dsimp only [pkrInt32MergeSpec]; rw [hsplit_r]
                          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨by simpa using hwt_trunc8, rfl, rfl, sp0_off_bd hsp0_208 (by decide)⟩ Entails.rfl)))
                      fun rv => ?_
                    ir_abi_simp; dsimp only [pkrInt32MergeSpec]
                    cases hmi : mergeVarintField wt restBs with
                    | some p =>
                      obtain ⟨val, nextBs⟩ := p; dsimp only
                      ir_pure_left hrv0; subst rv; ir_steps
                      obtain ⟨hnext_lt, hnext_drop⟩ := mergeUint32_some_suffix (nextBs := nextBs) (by rw [← mergeVarintField_eq_mergeUint32, hmi]; rfl)
                      have hnext_d : nextBs = bs.drop (bs.length - nextBs.length) :=
                        (drop_chain (by omega) hdrop_rest.1 (by omega) hnext_drop).2
                      have hres' : PreKeyRecord.deserialize bs = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length { st with id := val.truncate 32 } nextBs) := by
                        rw [hres, hstep_eq, hmf_eq, hmi]; rfl
                      refine ⟨fun _ => ?_, Bool.noConfusion⟩
                      refine IRReaches.conseq ?_ (hB3 nextBs { st with id := val.truncate 32 } s (by have := hdrop_rest.2; omega) hnext_d (B.inv_shrink hinv (by have := hdrop_rest.2; omega)) hres')
                      dsimp only [LoopInv]; rw [hsplit_r, cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by have := hdrop_rest.2; omega) (by omega)]; sep_perm
                    | none =>
                      dsimp only; ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
                      have hnz_err := prostDecodeErr0Own_peek_nz m.Block rv
                      ir_sep_apply hnz_err; ir_pure_left hrv_ne; ir_steps
                      have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                        rw [hres, hstep_eq, hmf_eq, hmi]; rfl
                      have hrv_ne0 : rv ≠ 0#64 := hrv_ne
                      rw [beq_eq_false_iff_ne.mpr hrv_ne0]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                      -- B19 -> B42 -> B44
                      have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 40) := uninit_split2 (m := 8) (n := 40)
                      ir_sep_rw [Entails.of_eq h112_sp]
                      ir_enter; ir_enter; ir_steps
                      ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
                      ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
                      ir_sep_rw [hcur_forget_err]
                      refine IRReaches.conseq (by rw [hsplit_r]; sep_perm) (hPush44 rv _ _ 2#64 st pa sa hres_err hpa hsa)
      -- B8: decode_varint_slice path
      let curPtr := slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)
      have hsplit_cur := ptsTo_split_at_drop (dq := dqSlice) hs_bd hle hd
      have hB8 : (∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false) →
          IRReaches protoPreKeyDeserIR callees ab post 8
            [.i64 curPtr, .i64 (BitVec.ofNat 64 curBs.length), .i64 (sp0 + 40#64), .i64 (sp0 + 32#64), .i64 sretPtr]
            (LoopInv st s curBs) tpost := by
        intro hcond
        dsimp only [LoopInv, ProstBufCursorOwn]
        ir_pure_left ⟨hc104, hc32, hcData⟩
        have h112_sp : ptsToUninit (sp0 + 112#64) 48 = (ptsToUninit (sp0 + 112#64) 24 ∗ ptsToUninit (sp0 + 136#64) 24) := uninit_split2 (m := 24) (n := 24)
        ir_enter
        refine wpOps_call0 (spec := abiCallSpec 3 0 (pkrDecodeVarintSliceSpec m.Heap m.Block B.Heap mcs physMin slotsMin (sp0 + 112#64) curPtr dqSlice curBs s))
          (R := ptsToUninit sp0 32 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToU64 (sp0 + 32#64) .full curPtr ∗
            ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length) ∗ B.Field1Own (sp0 + 48#64) s st.publicKey ∗
            B.Field2Own (sp0 + 72#64) s st.privateKey ∗ ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗
            ptsToUninit (sp0 + 136#64) 24 ∗ ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - curBs.length)) ∗ roPts)
          ⟨s, curBs.length, sp0 + 112#64, curPtr, curBs, hpos, rfl, Nat.le_trans hle hbs_cap, hcond, hinv, rfl⟩
          (by ir_abi_simp; dsimp only [pkrDecodeVarintSliceSpec]; rw [hsplit_cur, h112_sp]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro
                ⟨rfl, trivial, trivial, sp0_off_bd (off := 112) (sz := 24) hsp0_208 (by decide), hcData⟩ Entails.rfl))) ?_
        ir_abi_simp; dsimp only [pkrDecodeVarintSliceSpec]
        cases hdec : decodeVarint curBs with
        | some p =>
          obtain ⟨key, restBs⟩ := p; dsimp only
          have htag0_split : ptsToU64 (sp0 + 112#64) .full 0#64 = (ptsToU32 (sp0 + 112#64) .full 0#32 ∗ ptsToU32 (sp0 + 116#64) .full 0#32) := by
            dsimp only [ptsToU64, ptsToU32]; rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, ptsTo_append (by simp)]
            simp only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd]
          refine VDec.IR.wpOps.conseq (by sep_rw [Entails.of_eq htag0_split]; sep_perm) ?_
          ir_steps
          refine ⟨Bool.noConfusion, fun _ => ?_⟩
          -- B9 -> B10 -> B11 -> B12
          obtain ⟨k, hk1, hk2, hdrop_r⟩ := decodeVarintAux_suffix curBs 0 0 key restBs hdec
          have hlen_r : restBs.length = curBs.length - k := by rw [hdrop_r, List.length_drop]
          have hk_eq : curBs.length - restBs.length = k := by omega
          ir_enter; ir_steps
          rw [fuse_sub_CC, decide_eq_false (by simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : curBs.length < 2 ^ 64), Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : curBs.length - restBs.length < 2 ^ 64)]; omega)]
          refine ⟨Bool.noConfusion, fun _ => ?_⟩
          ir_enter; ir_steps
          ir_enter; ir_steps
          have hsub_len : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - restBs.length) = BitVec.ofNat 64 restBs.length := by
            rw [bv64_ofNat_sub (by omega) (by unfold FILE_CAP at hbs_cap; omega)]; congr 1; omega
          have hadv_ptr : curPtr + BitVec.ofNat 64 (curBs.length - restBs.length) = slicePtr + BitVec.ofNat 64 (bs.length - restBs.length) := by
            dsimp only [curPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
          have hforget24 : (ptsToU32 (sp0 + 112#64) .full 0#32 ∗ ptsToU32 (sp0 + 116#64) .full 0#32 ∗
              ptsToU64 (sp0 + 120#64) .full key ∗ ptsToU64 (sp0 + 128#64) .full (BitVec.ofNat 64 (curBs.length - restBs.length)) ∗
              ptsToUninit (sp0 + 136#64) 24) ⊢ |==> ptsToUninit (sp0 + 112#64) 48 := by
            sep_rw [Entails.of_eq htag0_split.symm]
            exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 (sp0 + 112#64) 0#64)
              (bupd_join_u (bupd_u64 (sp0 + 120#64) key) (bupd_join_u (bupd_u64 (sp0 + 128#64) (BitVec.ofNat 64 (curBs.length - restBs.length))) (bupd_intro (ptsToUninit (sp0 + 136#64) 24)))))
          ir_sep_rw [hforget24]
          refine IRReaches.conseq ?_ (hB12 key restBs hdec)
          dsimp only [LoopInv]; sep_rw [Entails.of_eq hsplit_cur.symm]; rw [hsub_len, hadv_ptr]
          have hbd_r : (curPtr + BitVec.ofNat 64 k).toNat + (curBs.length - k) ≤ 2 ^ 64 := cursor_advance_bound hcData hk2
          sep_rw [pkr_cur_pack sp0 (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)) restBs hc104 hc32
            (by rw [← hadv_ptr, hk_eq, hlen_r]; exact hbd_r)]
          sep_perm
        | none =>
          dsimp only; ir_exists boxPtr; ir_exists pad8; ir_exists pa; ir_exists sa; ir_pure_left ⟨hpad8, hpa, hsa⟩
          have htag1_split : ptsToU64 (sp0 + 112#64) .full 1#64 = (ptsToU32 (sp0 + 112#64) .full 1#32 ∗ ptsToU32 (sp0 + 116#64) .full 0#32) := by
            dsimp only [ptsToU64, ptsToU32]; rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, ptsTo_append (by simp)]
            simp only [AtomSep.length_leBytes32, BitVec.add_assoc, BitVec.reduceAdd]
          refine VDec.IR.wpOps.conseq (by sep_rw [Entails.of_eq htag1_split]; sep_perm) ?_
          ir_steps
          refine ⟨fun _ => ?_, Bool.noConfusion⟩
          -- B40 -> B33
          ir_enter; ir_steps
          have hdk_none : decodeKey curBs = none := by unfold decodeKey; rw [hdec]
          have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
            rw [hres, decodeLoop_step_key_none PreKeyRecordStructure.mergeField (by intro h; simp [h] at hpos) hdk_none]; rfl
          ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
          ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
          ir_sep_apply (prostDecodeErr0Own_to_box4 m.Block boxPtr)
          have hf_rest : (ptsToUninit sp0 32 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToU64 (sp0 + 32#64) .full curPtr ∗
              ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsToUninit (sp0 + 100#64) 4 ∗
              ptsToU32 (sp0 + 112#64) .full 1#32 ∗ ptsToU32 (sp0 + 116#64) .full 0#32 ∗
              ptsToU64 (sp0 + 120#64) .full boxPtr ∗ ptsTo (sp0 + 128#64) .full pad8 ∗ ptsToUninit (sp0 + 136#64) 24) ⊢
              |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 60) := by
            sep_rw [Entails.of_eq htag1_split.symm]
            exact Entails.trans (by sep_perm) (VDec.IR.bupd_sepConj_mono
              (bupd_join_u (bupd_intro (ptsToUninit sp0 32)) (bupd_join_u (bupd_u64 (sp0 + 32#64) curPtr) (bupd_u64 (sp0 + 40#64) (BitVec.ofNat 64 curBs.length))))
              (bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_join_u (bupd_u64 (sp0 + 104#64) (sp0 + 32#64)) (bupd_join_u (bupd_u64 (sp0 + 112#64) 1#64)
                (bupd_join_u (bupd_u64 (sp0 + 120#64) boxPtr) (bupd_join_u (bupd_u (a := sp0 + 128#64) hpad8) (bupd_intro (ptsToUninit (sp0 + 136#64) 24))))))))
          ir_sep_rw [hf_rest]
          refine IRReaches.conseq ?_ (hErr33 boxPtr st pa sa hres_err hpa hsa)
          sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm
      -- B4: dispatch on first byte b0 of curBs
      cases curBs with
      | nil => simp at hpos
      | cons b0 rest0 =>
        dsimp only [LoopInv, ProstBufCursorOwn]
        ir_pure_left ⟨hc104, hc32, hcData⟩
        have hsplit_head : ptsTo curPtr dqSlice (b0 :: rest0) = (ptsTo curPtr dqSlice [b0] ∗ ptsTo (curPtr + 1#64) dqSlice rest0) := by
          have h := ptsTo_append (addr := curPtr) (dq := dqSlice) (bs1 := [b0]) (bs2 := rest0) (by simp at hcData ⊢; omega)
          rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
        refine IRReaches.conseq (by dsimp only [curPtr] at hsplit_cur hsplit_head ⊢; rw [hsplit_cur, hsplit_head]; sep_perm) ?_
        ir_enter; ir_steps; constructor <;> intro hb7
        · -- b0 >= 0x80 -> B6: len > 10 ? B8 : B7
          ir_enter; rw [fuse_sub_HI]; constructor <;> intro hgt10
          · have h11 : 11 ≤ (b0 :: rest0).length := by
              have hlt := decide_eq_true_eq.mp hgt10
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega : (b0 :: rest0).length < 2 ^ 64)] at hlt; omega
            refine IRReaches.conseq ?_ (hB8 ⟨by simp, Or.inl h11⟩)
            dsimp only [LoopInv]; dsimp only [curPtr] at hsplit_head hsplit_cur ⊢
            sep_rw [Entails.of_eq hsplit_head.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]
            sep_rw [pkr_cur_pack sp0 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) (b0 :: rest0) hc104 hc32 hcData]
            sep_perm
          · -- B7: check last byte bit 7
            have hneL : (b0 :: rest0) ≠ [] := by simp
            obtain ⟨pLast, hpLast_eq, hsplit_last⟩ := ptsTo_split_last_at_m1 curPtr dqSlice (b0 :: rest0) hneL (by unfold FILE_CAP at hbs_cap; omega) hcData
            have hpLast' : pLast = curPtr + BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by bv_omega
            rw [hpLast'] at hsplit_last
            refine IRReaches.conseq (by dsimp only [curPtr] at hsplit_head hsplit_last ⊢; sep_rw [Entails.of_eq hsplit_head.symm]; sep_rw [Entails.of_eq hsplit_last]; sep_perm) ?_
            ir_enter; ir_steps; constructor <;> intro hlast7
            · -- B24: decode_varint_slow
              ir_enter
              refine wpOps_call2 (spec := abiCallSpec 1 2 (pkrDecodeVarintSlowSpec m.Heap m.Block B.Heap mcs physMin slotsMin (sp0 + 104#64) (sp0 + 32#64) curPtr dqSlice (b0 :: rest0) s))
                (R := ptsToUninit sp0 32 ∗ B.Field1Own (sp0 + 48#64) s st.publicKey ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗
                  ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48 ∗
                  ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice (bs.take (bs.length - (b0 :: rest0).length)) ∗ roPts)
                ⟨s, (b0 :: rest0).length, sp0 + 104#64, sp0 + 32#64, curPtr, b0 :: rest0, hpos, rfl, Nat.le_trans hle hbs_cap, hinv, rfl⟩
                (by ir_abi_simp; dsimp only [pkrDecodeVarintSlowSpec, SliceRefOwn]
                    dsimp only [curPtr] at hsplit_last hcData ⊢
                    sep_rw [Entails.of_eq hsplit_last.symm]
                    rw [show sp0 + 32#64 + 8#64 = sp0 + 40#64 by bv_omega]
                    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, hcData⟩ Entails.rfl)))
                fun rv0 rv1 => ?_
              ir_abi_simp; dsimp only [pkrDecodeVarintSlowSpec, SliceRefOwn]
              rcases Option.eq_none_or_eq_some (varintSlow (b0 :: rest0)) with hvs | ⟨⟨key, k⟩, hvs⟩
              · rw [hvs]; dsimp only
                ir_exists padBs; ir_exists pa; ir_exists sa; ir_pure_left ⟨hrv0, hpadBs, hpa, hsa⟩; subst rv0; ir_steps
                refine ⟨Bool.noConfusion, fun _ => ?_⟩
                ir_enter
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                have hdk_none : decodeKey (b0 :: rest0) = none := by unfold decodeKey; rw [hdec_none]
                have hres_err : PreKeyRecord.deserialize bs = .error .invalidProtobufEncoding := by
                  rw [hres, decodeLoop_step_key_none PreKeyRecordStructure.mergeField (by simp) hdk_none]; rfl
                ir_sep_apply (B.field1_to_own (sp0 + 48#64) s st.publicKey)
                ir_sep_apply (B.field2_to_own (sp0 + 72#64) s st.privateKey)
                ir_sep_apply (prostDecodeErrInner_to_box4 m.Block rv1 (c := 0) [] (prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl) (by decide))
                have hcf : (ptsToUninit sp0 32 ∗ ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗
                    ptsToU64 (sp0 + 32#64) .full (curPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length)) ∗
                    ptsToU64 (sp0 + 32#64 + 8#64) .full (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length)) ∗
                    ptsToUninit (sp0 + 100#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48) ⊢
                    |==> (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 100#64) 60) :=
                  Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (VDec.IR.bupd_sepConj_mono
                    (bupd_join_u (bupd_intro (ptsToUninit sp0 32))
                      (bupd_join_u (bupd_u64 (sp0 + 32#64) (curPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length)))
                        (bupd_u64 (sp0 + 40#64) (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length)))))
                    (bupd_join_u (bupd_intro (ptsToUninit (sp0 + 100#64) 4)) (bupd_join_u (bupd_u64 (sp0 + 104#64) (sp0 + 32#64)) (bupd_intro (ptsToUninit (sp0 + 112#64) 48)))))
                ir_sep_rw [hcf]
                refine IRReaches.conseq ?_ (hErr33 rv1 st pa sa hres_err hpa hsa)
                sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm
              · rw [hvs]; dsimp only
                ir_pure_left ⟨hrv0, hrv1⟩; subst rv0 rv1; ir_steps
                have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                let restBs := (b0 :: rest0).drop k
                have hlen_r : restBs.length = (b0 :: rest0).length - k := List.length_drop
                have hadv : curPtr + BitVec.ofNat 64 k = slicePtr + BitVec.ofNat 64 (bs.length - restBs.length) := by
                  dsimp only [curPtr]
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                    show bs.length - (b0 :: rest0).length + k = bs.length - restBs.length by omega]
                refine ⟨fun _ => ?_, Bool.noConfusion⟩
                refine IRReaches.conseq ?_ (hB12 key restBs hdec)
                have hcb : (slicePtr + BitVec.ofNat 64 (bs.length - restBs.length)).toNat + restBs.length ≤ 2 ^ 64 := by
                  rw [← hadv, hlen_r]; exact cursor_advance_bound hcData hk_le
                dsimp only [LoopInv, ProstBufCursorOwn]
                dsimp only [curPtr] at hadv hsplit_cur ⊢
                rw [hadv, ← hlen_r, hsplit_cur]
                exact Entails.trans (by sep_perm)
                  (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hc104, hc32, hcb⟩ Entails.rfl)))
            · -- last byte < 0x80 -> B8
              refine IRReaches.conseq ?_ (hB8 ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact hlast7)⟩)
              dsimp only [LoopInv]; dsimp only [curPtr] at hsplit_last hsplit_cur ⊢
              sep_rw [Entails.of_eq hsplit_last.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]
              sep_rw [pkr_cur_pack sp0 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) (b0 :: rest0) hc104 hc32 hcData]
              sep_perm
        · -- b0 < 0x80 -> B5 -> B11 -> B12 (1-byte fast path)
          have hdec1 : decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) :=
            decodeVarint_cons_bit7_false (by rw [← signExtend64_bit63]; exact hb7)
          ir_enter; ir_enter; ir_steps
          have hsub1 : bs.length - (rest0.length + 1) + 1 = bs.length - rest0.length := by simp at hle; omega
          have hlen1 : BitVec.ofNat 64 (rest0.length + 1) - 1#64 = BitVec.ofNat 64 rest0.length := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv64_ofNat_sub (by omega) (by unfold FILE_CAP at hbs_cap; simp at hle; omega)]; simp
          have hptr1 : curPtr + 1#64 = slicePtr + BitVec.ofNat 64 (bs.length - rest0.length) := by
            dsimp only [curPtr]
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
            exact congrArg (fun n => slicePtr + BitVec.ofNat 64 n) hsub1
          refine IRReaches.conseq ?_ (hB12 (b0.signExtend 64) rest0 hdec1)
          dsimp only [LoopInv]; dsimp only [curPtr] at hsplit_head hsplit_cur hptr1 ⊢
          sep_rw [Entails.of_eq hsplit_head.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]
          rw [hptr1, show (b0 :: rest0).length = rest0.length + 1 from rfl, hlen1,
              show sp0 + 32#64 + 8#64 = sp0 + 40#64 by bv_omega]
          sep_rw [pkr_cur_pack sp0 (slicePtr + BitVec.ofNat 64 (bs.length - rest0.length)) rest0 hc104 hc32
            (by rw [← hptr1, show rest0.length = (b0 :: rest0).length - 1 by simp]; exact cursor_advance_bound hcData (by simp))]
          sep_perm
    -- B0: entry
    have hab32 : ab 0 + BitVec.ofInt 64 32 = sp0 + 32#64 := by dsimp only [sp0]; bv_omega
    have hze1 : BitVec.zeroExtend 64 1#32 = 1#64 := by decide
    refine IRReaches.conseq (by rw [hsp0_split]; sep_perm) ?_
    ir_enter; ir_steps
    constructor <;> intro hempty
    · -- Empty slice fast path -> B26 -> B27
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hempty)
      subst hnil
      have hres_ok : PreKeyRecord.deserialize [] = .ok ⟨PreKeyRecordStructure.empty⟩ := rfl
      refine IRReaches.materialize_uninit_pre (sp0 + 100#64) 4 (by sep_perm) fun pad4 hpad4 => ?_
      have hp88 : (ptsToU64 (sp0 + 88#64) .full 0#64 ∗ ptsToU32 (sp0 + 96#64) .full 0#32 ∗ ptsTo (sp0 + 100#64) .full pad4) =
          ptsTo (sp0 + 88#64) .full (leBytes64 0#64 ++ leBytes32 0#32 ++ pad4) := by
        dsimp only [ptsToU64, ptsToU32]
        have h1 := ptsTo_append (addr := sp0 + 88#64) (dq := .full)
          (bs1 := leBytes64 0#64 ++ leBytes32 0#32) (bs2 := pad4) (by simp [hpad4])
        have h2 := ptsTo_append (addr := sp0 + 88#64) (dq := .full)
          (bs1 := leBytes64 0#64) (bs2 := leBytes32 0#32) (by simp)
        rw [h1, h2]
        simp only [AtomSep.length_leBytes64, AtomSep.length_leBytes32, List.length_append, sepConj_assoc]
        rw [show sp0 + 88#64 + BitVec.ofNat 64 (8 + 4) = sp0 + 100#64 by bv_omega,
            show sp0 + 88#64 + BitVec.ofNat 64 8 = sp0 + 96#64 by bv_omega]
      refine IRReaches.conseq (by simp only [BitVec.add_assoc, BitVec.reduceAdd, hab32, hze1]; sep_rw [Entails.of_eq hp88]; sep_perm) ?_
      ir_enter; ir_steps
      rw [le128_roundtrip (by simp [hpad4])]
      have h0_128 : (0#128 : BitVec 128) = word128OfBytesLE (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 0)) 0 := by decide
      rw [h0_128]
      have hj128 : (ptsToU64 (sp0 + 32#64) .full slicePtr ∗ ptsToU64 (sp0 + 40#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
          ptsToU64 (sp0 + 48#64) .full 0#64 ∗ ptsToU64 (sp0 + 56#64) .full 1#64 ∗
          ptsToU64 (sp0 + 64#64) .full 0#64 ∗ ptsToU64 (sp0 + 72#64) .full 0#64 ∗
          ptsToU64 (sp0 + 80#64) .full 1#64 ∗ ptsTo (sp0 + 88#64) .full (leBytes64 0#64 ++ leBytes32 0#32 ++ pad4) ∗
          ptsToU64 (sp0 + 104#64) .full (sp0 + 32#64) ∗ ptsToUninit (sp0 + 112#64) 48) ⊢
          |==> ptsToUninit (sp0 + 32#64) 128 :=
        bupd_join_u (bupd_u64 (sp0 + 32#64) slicePtr)
          (bupd_join_u (bupd_u64 (sp0 + 40#64) (BitVec.ofNat 64 ([] : List (BitVec 8)).length))
            (bupd_join_u (bupd_u64 (sp0 + 48#64) 0#64)
              (bupd_join_u (bupd_u64 (sp0 + 56#64) 1#64)
                (bupd_join_u (bupd_u64 (sp0 + 64#64) 0#64)
                  (bupd_join_u (bupd_u64 (sp0 + 72#64) 0#64)
                    (bupd_join_u (bupd_u64 (sp0 + 80#64) 1#64)
                      (bupd_join_u (bupd_u (a := sp0 + 88#64) (bs := leBytes64 0#64 ++ leBytes32 0#32 ++ pad4) (n := 16) (by simp [hpad4]))
                        (bupd_join_u (bupd_u64 (sp0 + 104#64) (sp0 + 32#64)) (bupd_intro (ptsToUninit (sp0 + 112#64) 48))))))))))
      ir_sep_rw [hj128]
      refine IRReaches.conseq ?_ (hOk27 PreKeyRecordStructure.empty 0 0 1#64 1#64 pad4 physAvail slotsAvail hres_ok (Nat.sub_le _ _) (Nat.sub_le _ _) hpad4
        ⟨Nat.le_refl _, by decide, by decide, by decide⟩ ⟨Nat.le_refl _, by decide, by decide, by decide⟩)
      dsimp only [PreKeyRecordStructure.empty, List.length_nil]
      simp only [↓reduceIte, AtomSep.emp_sepConj]
      sep_perm
    · -- Non-empty slice -> B1 -> B4
      have hpos : 1 ≤ bs.length := by
        have : bs.length ≠ 0 := fun h => Bool.eq_false_iff.mp hempty ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mpr h)
        omega
      ir_enter
      refine IRReaches.conseq (by simp only [BitVec.add_assoc, BitVec.reduceAdd, hab32, hze1]; exact Entails.rfl) ?_
      ir_sep_apply (hinit sp0 hsp0_208 hpa_need hsa_need hbs_cap)
      ir_exists s0; ir_pure_left hs0_inv
      refine IRReaches.conseq ?_ (hLoop bs.length bs PreKeyRecordStructure.empty s0 rfl hpos (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) hs0_inv rfl)
      dsimp only [LoopInv, PreKeyRecordStructure.empty]
      rw [Nat.sub_self, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      sep_rw [pkr_cur_pack sp0 slicePtr bs (sp0_off_bd hsp0_208 (by decide)) (sp0_off_bd hsp0_208 (by decide)) hs_bd]
      rw [ptsToUninit_add (addr := sp0) (m := 16) (n := 16) (by decide)]
      sep_perm
  -- Discharge roMem from ctx
  intro rb reqStack hsp hstack_ge
  have h1 := hspec0 rb reqStack hsp hstack_ge
  refine AtomSep.Reaches.mono_pre ?_ h1
  dsimp only [spec0, baseSpec, roMem, roPts, preKeyRecordDeserializeSpec]
  have hctx_dup : ctx ⊢ ctx ∗ roMem := by
    conv_lhs => rw [AtomSep.pers_dup ctx]
    exact sepConj_mono Entails.rfl h3e0_pts
  sep_rw [hctx_dup]; dsimp only [roMem, roPts]; sep_perm

/-! ## 3. `MallocngIface` Backend & Top-Level `AbiCallOk` Theorems -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp}
    (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
  exact sepExists_elim fun a => Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.rfl) (h a)

private theorem pack_ex_budget {Q : Nat → Nat → SepProp} {pa sa paLo saLo : Nat}
    (hpa : paLo ≤ pa) (hsa : saLo ≤ sa) :
    Q pa sa ⊢ ∃ₛ pa' sa' : Nat, ⌜paLo ≤ pa' ∧ saLo ≤ sa'⌝ ∗ Q pa' sa' := by
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem mallocng_bytes_merge {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap) (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (s : Nat × Nat) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8))
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_cap : rest.length ≤ FILE_CAP)
    (hs_inv : physMin + prostLoopPhys curLen ≤ s.1 ∧ slotsMin + prostLoopSlots curLen ≤ s.2) :
    AbiCallOk onExit (pl.atomAddr CodecsProstSpecs.prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block (fun p _ bs => RustVecU8Own m.Block p .full bs)
        (fun p _ bs => RustVecU8Own m.Block p .full bs) (fun st => m.Heap st.1 st.2)
        (fun st n => physMin + prostLoopPhys n ≤ st.1 ∧ slotsMin + prostLoopSlots n ≤ st.2)
        (stackCap - 208) physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s) := by
  obtain ⟨hsp_le, hmax_le⟩ := prostBytesMergeStepPhys_le (by unfold FILE_CAP at hrest_cap; omega)
  have hst_bm : 224 + CodecsProstSpecs.prostBytesMergeSubStack m ≤ stackCap - 208 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.1; omega
  refine AbiCallOk.conseq hst_bm
    (fun _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, by unfold FILE_CAP at hrest_cap; omega, hmax_le,
        by unfold prostLoopPhys at hs_inv; omega, by unfold prostLoopSlots at hs_inv; omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pkrBytesMergeSpec, prostBytesMergeVecSpec]
      cases hm_eq : mergeBytes wt rest with
      | some p =>
        obtain ⟨valBs, nextBs⟩ := p; dsimp only
        obtain ⟨_, hnext_lt, _⟩ := mergeBytes_some_suffix hm_eq
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hx0, hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (pa, sa))
        exact pure_sepConj_intro_left ⟨hx0, ⟨by unfold prostLoopPhys at hs_inv ⊢; omega,
          by unfold prostLoopSlots at hs_inv ⊢; omega⟩, fun _ _ => rfl⟩ Entails.rfl
      | none =>
        dsimp only
        refine sepExists_elim fun pa => sepExists_elim fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
        refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hs_inv; omega))
    (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s.1 s.2)

private noncomputable def pkrMallocngBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat)
    (hst : 208 + prostDecodeSubStack m ≤ stackCap)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    PkrLoopBackend ctx m dqSlice physMin slotsMin stackCap where
  State := Nat × Nat
  Inv := fun s n => physMin + prostLoopPhys n ≤ s.1 ∧ slotsMin + prostLoopSlots n ≤ s.2
  inv_shrink := fun hs hle => by unfold prostLoopPhys prostLoopSlots at hs ⊢; exact ⟨by omega, by omega⟩
  Heap := fun s => m.Heap s.1 s.2
  Field1Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  Field2Own := fun p _ bs => RustVecU8Own m.Block p .full bs
  field1_to_own := fun _ _ _ => Entails.rfl
  field2_to_own := fun _ _ _ => Entails.rfl
  exit_ok_heap := fun s hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  exit_err_heap := fun s _ _ hs => by
    refine pack_ex_budget ?_ ?_ <;> (unfold prostLoopPhys prostLoopSlots at hs; omega)
  bytes_merge_1 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  bytes_merge_2 := mallocng_bytes_merge m dqSlice physMin slotsMin stackCap hst hprost
  int32_merge := fun s _ wt valPtr bufPtrPtr slicePtr restPtr oldVal rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; have hb := (prostDecodeSubStack_bounds m).2.1; omega)
      (fun _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrInt32MergeSpec, prostInt32MergeSpec]
        cases mergeVarintField wt rest with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.int32_merge_ok wt valPtr bufPtrPtr slicePtr restPtr dqSlice oldVal rest s.1 s.2)
  skip_field := fun s _ wt tag32 bufPtrPtr slicePtr restPtr rest _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by decide, by unfold FILE_CAP at hcap; omega,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrSkipFieldSpec, prostSkipFieldSpec]
        cases skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
        | some _ => exact Entails.rfl
        | none =>
          dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          refine pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl <;> (unfold prostLoopPhys prostLoopSlots at hinv; omega))
      (hprost.skip_field_ok wt tag32 100 bufPtrPtr slicePtr restPtr dqSlice rest s.1 s.2)
  decode_varint_slice := fun s _ sretPtr curPtr curBs _ _ hcap hcond hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]; have hb := (prostDecodeSubStack_bounds m).1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        apply pure_sepConj_elim_left; rintro ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, hcond, by unfold FILE_CAP at hcap; omega, h3, h4,
          by unfold prostLoopPhys at hinv; omega, by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSliceSpec, decodeVarintSliceSpec]
        cases decodeVarint curBs with
        | some p => obtain ⟨_, _⟩ := p; exact Entails.rfl
        | none =>
          dsimp only
          refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
          refine Entails.trans ?_ (sepExists_intro _ boxPtr); refine Entails.trans ?_ (sepExists_intro _ pad8)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hpad8, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)
      (hprost.decode_varint_slice_ok sretPtr curPtr dqSlice curBs s.1 s.2)
  decode_varint_slow := fun s _ outerPtr slicePtr curPtr curBs _ _ hcap hinv => by
    have hc72 := prostCost72_bounds
    refine AbiCallOk.conseq (by dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; have hb := (prostDecodeSubStack_bounds m).2.2.2.2.1; omega)
      (fun _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; apply pure_sepConj_elim_left; rintro ⟨h0, h1⟩
        exact pure_sepConj_intro_left ⟨h0, by unfold FILE_CAP at hcap; omega, h1⟩
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left ⟨by unfold prostLoopPhys at hinv; omega,
              by unfold prostLoopSlots at hinv; omega⟩ Entails.rfl)))))
      (fun _ _ => by
        dsimp only [pkrDecodeVarintSlowSpec, decodeVarintSlowCallSpec, DecodeVarintSlowPost]
        cases varintSlow curBs with
        | some p =>
          obtain ⟨_, _⟩ := p; dsimp only
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
        | none =>
          dsimp only; rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
          refine entails_pull_exists fun padBs => ?_
          rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hx0, hpad⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ padBs)
          refine Entails.trans ?_ (sepExists_intro _ (s.1 - mallocPhysCost 72))
          refine Entails.trans ?_ (sepExists_intro _ (s.2 - mallocSlotsCost 72))
          exact pure_sepConj_intro_left ⟨hx0, hpad, by unfold prostLoopPhys at hinv; omega,
            by unfold prostLoopSlots at hinv; omega⟩ (by sep_perm))
      (hspqr.decode_varint_slow_ok outerPtr slicePtr curPtr .full dqSlice curBs s.1 s.2)

theorem pre_key_record_deserialize_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordDeserializeAtom.id) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  let B := pkrMallocngBackend m dqSlice (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed hst hspqr hprost
  refine pre_key_record_deserialize_gen_atom_ok B sretPtr slicePtr bs hst ?_ hpl halloc hcodecs hrt hm hwire
  intro sp0 hsp208_bd hpa_need hsa_need hbs_cap
  have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own m.Block p .full [] := fun p hp24 => by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ (by sep_cancel)
  have hv1 := hv_empty (sp0 + 48#64) (sp0_off_bd hsp208_bd (by decide))
  have hv2 := hv_empty (sp0 + 72#64) (sp0_off_bd hsp208_bd (by decide))
  rw [show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 48#64) + 16#64 = sp0 + 64#64 by rw [BitVec.add_assoc]; rfl] at hv1
  rw [show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      show (sp0 + 72#64) + 16#64 = sp0 + 88#64 by rw [BitVec.add_assoc]; rfl] at hv2
  obtain ⟨hlp_phys, hlp_slots⟩ := prostLoop_le_budget hbs_cap
  refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
  refine pure_sepConj_intro_left
    ⟨by unfold DECODE_SPK_PHYS CodecsPreKey1.IO_STEP_PHYS FILE_CAP at hpn; omega,
     by unfold DECODE_SPK_SLOTS CodecsPreKey1.IO_STEP_SLOTS FILE_CAP at hsn; omega⟩ ?_
  dsimp only [B, pkrMallocngBackend]; sep_rw [hv1]; sep_rw [hv2]; sep_frame

theorem pre_key_record_deserialize_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : DECODE_SPK_PHYS ≤ physNeed) (hsn : DECODE_SPK_SLOTS ≤ slotsNeed)
    (hst : 208 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show preKeyRecordDeserializeSym =
      "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize" from rfl,
    hpl.sym_43]
  exact pre_key_record_deserialize_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed hpn hsn hst hpl halloc hcodecs hrt hm hwire hspqr hprost

/-- Specialization of `pre_key_record_deserialize_sym_ok` to concrete `[EXTDEPS-CONTRACT-SYNC-2+3]`
budgets (`DECODE_SPK_PHYS`, `DECODE_SPK_SLOTS`, and `32768 + max(64, malloc/realloc/free)`). -/
theorem pre_key_record_deserialize_sym_32k_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS
        (32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))) :=
  pre_key_record_deserialize_sym_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail DECODE_SPK_PHYS DECODE_SPK_SLOTS _
    (Nat.le_refl _) (Nat.le_refl _) (by unfold prostDecodeSubStack; omega)
    hpl halloc hcodecs hrt hm hwire hspqr hprost

end LibsignalBinary.Proofs.Protocol.CodecsPreKey
