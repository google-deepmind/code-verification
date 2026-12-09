/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Sub-Atom Windows & Return Epilogues (`Cli.HandshakeDecryptPrekey1`)

Proves `reaches_with_mdpSub` (`O(window)` sub-atom stepping and calling for
`messageDecryptPrekeyClosureAtom`), bitwise word-reassembly lemmas, and the shared return and
`SessionRecord` drop epilogues (`+0x35e0`, `+0x35bc`, `+0x3588`, `+0x3558`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  Reaches ReachesAt StackBelow stackBelow_free_uninit regsOwn emp pers_dup
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left sepExists_intro sepImp_mp bupd_frame_r)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (cliDropGlueGetIdentityClosureAtom DynFutureVtableLoaded)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_atomAddr_ne shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom hrm_ctx_mdp_closure)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff ite_true_of)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx reaches_forget_vecHdr24 reaches_forget_vec_data
  ofNat64_eq_one_iff ofNat64_sub_one ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq reaches_apply_sub sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DropGlue.dropGlueSessionStructureSpec_frameX30

/-! ## 1. `MdpArgs`, Word/Bitwise Helpers, & `messageDecryptPrekeyClosureAtom` Sub-Atom Combinators -/

structure MdpArgs where
  (pollSretPtr futPtr cxPtr ctPtr remoteAddrPtr localAddrPtr : BitVec 64)
  (sessionStorePtr identityStorePtr preKeyStorePtr signedPreKeyStorePtr : BitVec 64)
  (kyberPreKeyStorePtr csprngPtr wakerVt : BitVec 64)

@[expose] def MdpArgsValid (a : MdpArgs) : Prop :=
  a.pollSretPtr ≠ 0#64 ∧ a.pollSretPtr.toNat % 8 = 0 ∧ a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
  a.futPtr ≠ 0#64 ∧ a.futPtr.toNat % 16 = 0 ∧ a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
  a.cxPtr ≠ 0#64 ∧ a.cxPtr.toNat % 8 = 0 ∧ a.cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
  a.ctPtr ≠ 0#64 ∧ a.ctPtr.toNat % 8 = 0 ∧ a.ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
  a.remoteAddrPtr ≠ 0#64 ∧ a.remoteAddrPtr.toNat % 8 = 0 ∧ a.localAddrPtr ≠ 0#64 ∧ a.localAddrPtr.toNat % 8 = 0 ∧
  a.sessionStorePtr ≠ 0#64 ∧ a.sessionStorePtr.toNat % 8 = 0 ∧ a.identityStorePtr ≠ 0#64 ∧ a.identityStorePtr.toNat % 8 = 0 ∧
  a.preKeyStorePtr ≠ 0#64 ∧ a.preKeyStorePtr.toNat % 8 = 0 ∧ a.signedPreKeyStorePtr ≠ 0#64 ∧ a.signedPreKeyStorePtr.toNat % 8 = 0 ∧
  a.kyberPreKeyStorePtr ≠ 0#64 ∧ a.kyberPreKeyStorePtr.toNat % 8 = 0 ∧ a.csprngPtr ≠ 0#64

@[expose] def MdpWakerCtx (a : MdpArgs) : SepProp :=
  ptsToU64 a.cxPtr .full a.wakerVt ∗ ptsToU64 (a.cxPtr + 8#64) .full a.wakerVt ∗ ptsToU64 (a.cxPtr + 16#64) .full 0#64

theorem simdV10To15Eq_upd {r0 r1 r2 : MachineRegs} (h1 : SimdV10To15Eq r0 r1)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    SimdV10To15Eq r0 r2 := by
  rcases h1 with ⟨e10, e11, e12, e13, e14, e15⟩
  exact ⟨h10 ▸ e10, h11 ▸ e11, h12 ▸ e12, h13 ▸ e13, h14 ▸ e14, h15 ▸ e15⟩

theorem reaches_pers_extract {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Q R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hq : ctx ⊢ Q) (hk : Reaches onExit pc (ctx ∗ Q ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx)))
    (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R hq)))) hk

theorem reaches_bupd_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B Frame : SepProp} {post : BitVec 64 → SepProp}
    (hstep : A ⊢ |==> B) (hperm : P ⊢ A ∗ Frame) (hk : Reaches onExit pc (B ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left Frame hstep) (bupd_frame_r B Frame))) hk

theorem reaches_with_fut_vt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    {vtAtom : ObjDataAtom} {pollAtom : CodeAtom} {futSz : Nat}
    (hvt : ctx ⊢ DynFutureVtableLoaded pl vtAtom pollAtom futSz)
    (hk : let vtAddr := pl.atomAddr vtAtom.id
      Reaches onExit pc (ctx ∗ ptsToU64 vtAddr .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ∗
        ptsToU64 (vtAddr + 0x08#64) .discarded (BitVec.ofNat 64 futSz) ∗
        ptsToU64 (vtAddr + 0x10#64) .discarded 8#64 ∗
        ptsToU64 (vtAddr + 0x18#64) .discarded (pl.atomAddr pollAtom.id) ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine reaches_pers_extract hvt ?_; unfold DynFutureVtableLoaded; dsimp only
  sym_open_inv; exact Reaches.mono_pre (by sep_perm) hk

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have htake : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have htlen : (bs.take 4).length = 4 := by simp [hlen]
  have hdlen : (bs.drop 4).length = n := by simp [hlen]
  conv_lhs => rw [htake]; rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hw : word32OfBytesLE (bs.take 4) 0 = word32OfBytesLE bs 0 := by
    have h1 := leBytes32_word32_exact htlen
    have h2 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) (h1.trans h2.symm)
  rw [show p + BitVec.ofNat 64 4 = p + 4#64 from rfl, ← leBytes32_word32_exact htlen, hw]; rfl

theorem ptsToU32_pair_u64 (p : BitVec 64) (w : BitVec 64) :
    (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) =
      ptsToU64 p .full w := by
  dsimp only [ptsToU32, ptsToU64]
  have hbytes : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi;
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
         hi, show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
         show 24 + i < 32 by omega, Nat.zero_add, decide_true, Bool.true_and];
       try (congr 1; omega))
  have h1 : (leBytes32 (w.truncate 32)).length = 4 := rfl
  have h2 : (leBytes32 ((w >>> 32).truncate 32)).length = 4 := rfl
  rw [← hbytes, ptsTo_append (addr := p) (by rw [h1, h2]; decide)]; rfl

theorem split_tail40_for_exit (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU32 p .full (word32OfBytesLE tail40 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU32 (p + 36#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) hlen, split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [hlen]),
      split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [hlen]),
      split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail40_words5 (p : BitVec 64) {tail40 : List (BitVec 8)} (hlen : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU64 p .full (word64OfBytesLE tail40 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) hlen, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hlen]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [hlen]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 tail40)))) = [] := by simp [hlen]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem evalBitfield_bfi_8_56 {dst src w : BitVec 64}
    (h0 : dst.truncate 8 = w.truncate 8) (h1 : src.truncate 56 = (w >>> 8).truncate 56) :
    (dst &&& 0x00000000000000ff#64) ||| ((src &&& 0x00ffffffffffffff#64) <<< 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases h8 : i < 8
  · have hm : (0x00000000000000ff#64).getLsbD i = true := (by decide : ∀ k : Fin 8, (0xff#64).getLsbD k.val = true) ⟨i, h8⟩
    have heq := congrArg (fun x : BitVec 8 => x.getLsbD i) h0
    simp only [BitVec.getLsbD_setWidth, h8, decide_true, Bool.true_and] at heq
    rw [hm, heq]; simp only [h8, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_true]
  · have hm0 : (0x00000000000000ff#64).getLsbD i = false :=
      (by decide : ∀ k : Fin 64, ¬ k.val < 8 → (0xff#64).getLsbD k.val = false) ⟨i, hi⟩ h8
    have hm56 : (0x00ffffffffffffff#64).getLsbD (i - 8) = true :=
      (by decide : ∀ k : Fin 56, (0x00ffffffffffffff#64).getLsbD k.val = true) ⟨i - 8, by omega⟩
    have heq := congrArg (fun x : BitVec 56 => x.getLsbD (i - 8)) h1
    simp only [BitVec.getLsbD_setWidth, show i - 8 < 56 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega] at heq
    rw [hm0, hm56, heq]; simp only [hi, h8, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or]

theorem evalBitfield_bfi_32_32 {dst src w : BitVec 64}
    (h0 : dst.truncate 32 = w.truncate 32) (h1 : src.truncate 32 = (w >>> 32).truncate 32) :
    (dst &&& 0x00000000ffffffff#64) ||| ((src &&& 0x00000000ffffffff#64) <<< 32) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases h32 : i < 32
  · have hm : (0x00000000ffffffff#64).getLsbD i = true :=
      (by decide : ∀ k : Fin 32, (0xffffffff#64).getLsbD k.val = true) ⟨i, h32⟩
    have heq := congrArg (fun x : BitVec 32 => x.getLsbD i) h0
    simp only [BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and] at heq
    rw [hm, heq]; simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_true]
  · have hm0 : (0x00000000ffffffff#64).getLsbD i = false :=
      (by decide : ∀ k : Fin 64, ¬ k.val < 32 → (0xffffffff#64).getLsbD k.val = false) ⟨i, hi⟩ h32
    have hm32 : (0x00000000ffffffff#64).getLsbD (i - 32) = true :=
      (by decide : ∀ k : Fin 32, (0xffffffff#64).getLsbD k.val = true) ⟨i - 32, by omega⟩
    have heq := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) h1
    simp only [BitVec.getLsbD_setWidth, show i - 32 < 32 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, show 32 + (i - 32) = i by omega] at heq
    rw [hm0, hm32, heq]; simp only [hi, h32, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or]

theorem orr_lo32_hi32 {lo hi w : BitVec 64}
    (h0 : lo.truncate 32 = w.truncate 32) (h1 : hi.truncate 32 = (w >>> 32).truncate 32) :
    (lo.truncate 32).zeroExtend 64 ||| (hi <<< 32) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi_lt, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have heq := congrArg (fun x : BitVec 32 => x.getLsbD i) h0
    simp only [BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and] at heq
    rw [heq]; simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and]
  · have heq := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) h1
    simp only [BitVec.getLsbD_setWidth, show i - 32 < 32 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, show 32 + (i - 32) = i by omega] at heq
    rw [heq]; simp only [h32, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]

theorem zext32_or_shift32_lo (a b : BitVec 32) :
    ((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)).truncate 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, show i < 64 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]

theorem zext32_or_shift32_hi (a b : BitVec 32) :
    (((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)) >>> 32).truncate 32 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha : a.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge a (32 + i) (by omega)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, ha, show i < 64 by omega, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show 32 + i - 32 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]

@[local simp] theorem readSlice16_leBytes64_pair (x y : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 x ++ leBytes64 y) 0 16 = leBytes64 x ++ leBytes64 y := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp] theorem word64_leBytes64_pair_0 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0 = x := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) h

@[local simp] theorem word64_leBytes64_pair_8 (x y : BitVec 64) :
    word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8 = y := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8) = leBytes64 y := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 y)).take 8 = leBytes64 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) h

@[local simp] theorem zext128_trunc64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

theorem liftMdpSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftMdpAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec) (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_mdpSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hok : checkSubCodeAtom messageDecryptPrekeyClosureAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub],
        (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff) (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans (hrm_ctx_mdp_closure hctx) (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr messageDecryptPrekeyClosureAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
      (subId := subAtom.id) (startOff := startOff) hpl.no_veneers
  rw [hpc]; exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)

class SepJoin (A B : SepProp) (C : outParam SepProp) where eq : A ∗ B = C
instance (priority := 100) sepJoin_emp_l {B : SepProp} : SepJoin emp B B := ⟨emp_sepConj B⟩
instance (priority := 90) sepJoin_emp_r {A : SepProp} : SepJoin A emp A := ⟨sepConj_emp A⟩
instance (priority := 10) sepJoin_def {A B : SepProp} : SepJoin A B (A ∗ B) := ⟨rfl⟩

class HasCtx (ctx P : SepProp) where dup : P ⊢ ctx ∗ P
instance (priority := 100) hasCtx_self {ctx : SepProp} [SepPersistent ctx] : HasCtx ctx ctx := ⟨Entails.of_eq (pers_dup ctx)⟩
instance (priority := 90) hasCtx_l {ctx A B : SepProp} [h : HasCtx ctx A] : HasCtx ctx (A ∗ B) :=
  ⟨Entails.trans (sepConj_mono_left B h.dup) (Entails.of_eq (sepConj_assoc ctx A B))⟩
instance (priority := 80) hasCtx_r {ctx A B : SepProp} [h : HasCtx ctx B] : HasCtx ctx (A ∗ B) :=
  ⟨Entails.trans (sepConj_mono_right A h.dup) (Entails.of_eq (by rw [← sepConj_assoc, sepConj_comm A ctx, sepConj_assoc]))⟩

class StripMdpSub (ctx P : SepProp) (Q : outParam SepProp) where entails : P ⊢ Q
instance (priority := 100) stripMdpSub_sep {ctx A B A' B' C : SepProp} [ha : StripMdpSub ctx A A'] [hb : StripMdpSub ctx B B'] [hj : SepJoin A' B' C] :
    StripMdpSub ctx (A ∗ B) C := ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 90) stripMdpSub_ctx {ctx : SepProp} : StripMdpSub ctx ctx emp := ⟨by sep_cancel⟩
instance (priority := 90) stripMdpSub_atom {ctx : SepProp} {a : CodeAtom} {p : LinkPlacement} : StripMdpSub ctx (CodeAtomLoaded a p) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripMdpSub_emp {ctx : SepProp} : StripMdpSub ctx emp emp := ⟨Entails.rfl⟩
instance (priority := 10) stripMdpSub_keep {ctx P : SepProp} : StripMdpSub ctx P P := ⟨Entails.rfl⟩

theorem exit_mdpSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr messageDecryptPrekeyClosureAtom.id + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

macro "exit_mdp_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; · (dsimp only [shiftAtomPl, shiftAtomAddr]; rw [ite_true_of (by decide)]; repeat rw [BitVec.add_assoc]; first | rfl | (congr 1; decide))))

private theorem reaches_finish_ex {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : MachineRegs → Prop} {R : MachineRegs → SepProp}
    (r : MachineRegs) (hq : Q r) (h : P ⊢ R r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ⌜Q r'⌝ ∗ R r') :=
  Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hq h)
    (sepExists_intro (fun r' => ⌜Q r'⌝ ∗ R r') r)) (Reaches.refl onExit pc _)

theorem forget_ptsTo_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n := by rfl) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

theorem merge_uninit_eq (addr : BitVec 64) (m n mn : Nat) (hmn : m + n = mn := by decide) (h : mn ≤ 2 ^ 64 := by decide) :
    (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) = ptsToUninit addr mn := by
  subst hmn; exact (ptsToUninit_add h).symm

theorem reaches_merge_uninit_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (m n mn : Nat) (hmn : m + n = mn := by decide) (h : mn ≤ 2 ^ 64 := by decide)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr mn ∗ R) post) : Reaches onExit pc P post := by
  subst hmn; exact reaches_merge_uninit addr m n h hperm hk

/-! ## 2. Pre-Verified Return & `SessionRecord` Drop Window (`0x3558..0x3604`) -/

@[expose] def mdpWin3558Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x3558 }, align := 4
    bytes := [
      0xaa1303e0#32, 0xf84f8c08#32, 0xb100051f#32, 0x54000040#32, 0x94000000#32, 0xa94ee275#32, 0xb4000198#32, 0x910022b9#32,
      0x14000004#32, 0xf1000718#32, 0x91006339#32, 0x540000e0#32, 0xf85f8321#32, 0xb4ffff81#32, 0xf9400320#32, 0x52800022#32,
      0x94000000#32, 0x17fffff8#32, 0xf9407268#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1503e0#32, 0x52800102#32, 0xd37df101#32,
      0x94000000#32, 0xad4b0760#32, 0x52800028#32, 0xb943a3e9#32, 0xf9000297#32, 0xb9000a96#32, 0x3c80c280#32, 0x3c81c281#32,
      0xb9002e89#32, 0x390b0268#32, 0x913203ff#32, 0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
      0xa9417bfd#32, 0x6cc723e9#32, 0xd65f03c0#32
    ].flatMap leBytes32
    relocs := [
      { offset := 0x10, kind := .call26, target := .atom { unit := "libsignal_cli_handshake", idx := 6 } 0, addend := 0 },
      { offset := 0x40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
    ] }

set_option maxRecDepth 100000 in
theorem mdpWin3558Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3558Atom 0x3558 = true := by decide

/-! ## 3. Shared Return (`+0x35e0`, `+0x35bc`) & `SessionRecord` Drop (`+0x3588`, `+0x3558`) -/

private theorem reaches_free_mdpStack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (rb0 : MachineRegs) (rem : Nat) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 0xcf0#64) rem ∗
      ptsToUninit (rb0.sp - 0xcf0#64) 0xc80 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp (rem + 3312) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [MdpSavedRegs]
  have hl16 (x y : BitVec 64) : (leBytes64 x ++ leBytes64 y).length = 16 := rfl
  let sb := rb0.sp - 0x70#64
  refine reaches_forget_ptsTo sb 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_; refine reaches_forget_ptsTo (sb + 0x10#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 16 16 32 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (sb + 0x20#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 32 16 48 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (sb + 0x30#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 48 16 64 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (sb + 0x40#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 64 16 80 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (sb + 0x50#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 80 16 96 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo (sb + 0x60#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit_eq sb 96 16 112 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hsb : (rb0.sp - 0xcf0#64) + 0xc80#64 = sb := by dsimp only [sb]; bv_omega
  refine reaches_merge_uninit_eq (rb0.sp - 0xcf0#64) 0xc80 112 3312 rfl (by decide)
    (by rw [show BitVec.ofNat 64 0xc80 = 0xc80#64 from rfl, hsb]; sep_frame; exact Entails.rfl) ?_
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3312) hf_le
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 3312#64) rem ∗ ptsToUninit (rb0.sp - 3312#64) 3312) ∗ R) ?_) hk
  rw [hfree]; exact Entails.rfl

theorem mdp_ret_at_35e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3312 ≤ rb0.sp.toNat) (hsp : rb.sp = rb0.sp - 0xcf0#64) (hsimd : SimdV10To15Eq rb0 rb) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit spF 0xc80 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ Out)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF; have _ := hsp0
  refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x88 hpl hctx mdpWin3558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  rw [hr]; dsimp only [MdpSavedRegs, spF]; sym_steps 8
  refine reaches_free_mdpStack rb0 rem hf_le (by dsimp only [MdpSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  have hcs : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨e10, e11, e12, e13, e14, e15⟩
    exact { x19_eq := by dsimp only [rbFin]; simp, x20_eq := by dsimp only [rbFin]; simp,
            x21_eq := by dsimp only [rbFin]; simp, x22_eq := by dsimp only [rbFin]; simp,
            x23_eq := by dsimp only [rbFin]; simp, x24_eq := by dsimp only [rbFin]; simp,
            x25_eq := by dsimp only [rbFin]; simp, x26_eq := by dsimp only [rbFin]; simp,
            x27_eq := by dsimp only [rbFin]; simp, x28_eq := by dsimp only [rbFin]; simp,
            x29_eq := by dsimp only [rbFin]; simp, sp_eq := by dsimp only [rbFin],
            d8_eq := by dsimp only [rbFin]; simp, d9_eq := by dsimp only [rbFin]; simp,
            d10_eq := e10, d11_eq := e11, d12_eq := e12, d13_eq := e13, d14_eq := e14, d15_eq := e15 }
  have hx30_fin : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 0 16) 8 = rb0.x30 := by
    rw [readSlice16_leBytes64_pair, word64_leBytes64_pair_8]
  try rw [hx30_fin]
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ?_
    (sepExists_intro (fun r => ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) rbFin))
  exact pure_sepConj_intro_left hcs (by sep_perm)

theorem mdp_exit_at_35bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem : Nat} {w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {optPt : Option (List (BitVec 8))} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx23 : rb.x23 = w0)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE tail40 0) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr optPt ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x380 ∗
        ptsTo (spF + 0x380#64) .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
        ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        ptsToUninit (spF + 0x3a4#64) 0x8dc ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr optPt) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  rcases ha with ⟨_, hsret_al, hsret_48, _, _, hfut_bnd, _⟩
  have _ := hsret_al; have _ := hsret_48; have _ := hfut_bnd; intro spF
  refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x64 hpl hctx mdpWin3558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64, x23 := w0 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx27 hx23 ⊢; rw [hsp, hx19, hx20, hx27, hx23]
  rw [hr]; dsimp only [spF]; rw [← ptsToU128_pair_eq, show ((rb0.sp - 0xcf0#64) + 0x380#64) + 16#64 = (rb0.sp - 0xcf0#64) + 0x390#64 by bv_omega]
  sym_steps 9; sym_bind_regs rb1; exit_mdp_to ctx 0x35e0#64
  sep_rw [forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x380#64) (leBytes128 (word128OfBytesLE (tail40.drop 4) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x390#64) (leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) 16,
          forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x3a0#64) (leBytes32 (word32OfBytesLE (tail40.drop 36) 0)) 4,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x380 16 0x390,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x390 16 0x3a0,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x3a0 4 0x3a4,
          merge_uninit_eq (rb0.sp - 0xcf0#64) 0x3a4 0x8dc 0xc80]
  let SretPts : SepProp :=
    ptsToU64 a.pollSretPtr .full w0 ∗ ptsToU32 (a.pollSretPtr + 8#64) .full (rb.x22.truncate 32) ∗
    ptsToU128 (a.pollSretPtr + 0xc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
    ptsToU128 (a.pollSretPtr + 0x1c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
    ptsToU32 (a.pollSretPtr + 0x2c#64) .full (word32OfBytesLE (tail40.drop 36) 0)
  have hsret : SretPts ⊢ ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40 := by
    dsimp only [SretPts]; rw [hw22, split_tail40_for_exit (a.pollSretPtr + 8#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hout : (SretPts ∗
      ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
        PollReadyVecResultOwn m.Block a.pollSretPtr optPt) ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Frame) ⊢ Out := by
    have h1 (R : SepProp) : ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) ∗
        (((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr optPt) ∗ R)) ⊢
        PollReadyVecResultOwn m.Block a.pollSretPtr optPt ∗ R :=
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left R (sepImp_mp_swap _ _))
    exact Entails.trans (by dsimp only [SretPts]; sep_perm)
      (Entails.trans (sepConj_mono_left _ hsret)
        (Entails.trans (h1 (ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Frame))
          (Entails.trans (by sep_perm) hwand)))
  dsimp only [SretPts, ptsToU64, ptsToU32, ptsToU128, ptsToU8] at hout
  sep_rw [hout]
  exact Reaches.mono_pre (by sep_perm) (mdp_ret_at_35e0 (rb := rb1) hpl hctx hsp0 hf_le rfl (simdV10To15Eq_upd hsimd))

private theorem mdp_drop_vec_elem_3588 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {spF outerBuf curPtr nVal : BitVec 64} {rem pa sa : Nat}
    {w0 : BitVec 64} {w22v : BitVec 32} {v : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hfree : m.freeStackNeed ≤ rem)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx21 : rb.x21 = outerBuf) (hx23 : rb.x23 = w0) (hw22 : rb.x22.truncate 32 = w22v)
    (hx27 : rb.x27 = spF + 0x220#64) (hx24 : rb.x24 = nVal) (hx25 : rb.x25 = curPtr + 8#64)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3588#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x357c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8Own m.Block curPtr .full v ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧ r1.x21 = outerBuf ∧
          r1.x23 = w0 ∧ r1.x22.truncate 32 = w22v ∧ r1.x27 = spF + 0x220#64 ∧
          r1.x24 = nVal ∧ r1.x25 = curPtr + 8#64 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit curPtr 24 ∗ m.Heap pa sa) := by
  unfold ReachesAt; sym_open_inv [RustVecU8Own]
  refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x30 hpl hctx mdpWin3558Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := outerBuf,
                           x23 := w0, x27 := spF + 0x220#64, x24 := nVal, x25 := curPtr + 8#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx27 hx24 hx25 ⊢; rw [hsp, hx19, hx20, hx21, hx23, hx27, hx24, hx25]
  rw [hr]; sym_steps 1; sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]; exit_mdp_to ctx 0x357c#64; sym_bind_regs r1
    refine reaches_forget_vecHdr24 curPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, rfl, hw22, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩ (by sep_cancel)
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps 2; have _ := hno_ven mdpWin3558Atom.id 0x40; have _ := hsp_al; have _ := hfree
    sym_call (liftMdpSymOk mdpWin3558Atom 0x3558 (dealloc_no_refund_in_hrm_ctx m bufPtr cap pa sa hpl hrt hm))
    have hcs := ‹CalleeSavedPreserved _ _›; sym_steps 1; exit_mdp_to ctx 0x357c#64; sym_bind_regs r1
    refine reaches_forget_vecHdr24 curPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, rfl, hw22, rfl, rfl, rfl,
      simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)⟩ (by sep_cancel)

/-- Drops a non-empty `RustVecU8SliceOwn` (`+0x3588..+0x35a0`) inside `SessionRecord.previous_sessions`. -/
theorem mdp_drop_vec_slice_3588 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 : MachineRegs} {spF outerBuf : BitVec 64} {rem pa sa : Nat} {w0 : BitVec 64} {w22v : BitVec 32}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hfree : m.freeStackNeed ≤ rem) (vs : List (List (BitVec 8))) :
    ∀ (v : List (BitVec 8)) (curPtr : BitVec 64) (rb : MachineRegs),
      (v :: vs).length < 2 ^ 63 → curPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      rb.sp = spF → rb.x19 = a.futPtr → rb.x20 = a.pollSretPtr → rb.x21 = outerBuf →
      rb.x23 = w0 → rb.x22.truncate 32 = w22v → rb.x27 = spF + 0x220#64 →
      rb.x24 = BitVec.ofNat 64 (v :: vs).length → rb.x25 = curPtr + 8#64 → SimdV10To15Eq rb0 rb →
      ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3588#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35a0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8SliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧ rb'.x21 = outerBuf ∧
            rb'.x23 = w0 ∧ rb'.x22.truncate 32 = w22v ∧ rb'.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF rem ∗ ptsToUninit curPtr (24 * (v :: vs).length) ∗ m.Heap pa sa) := by
  induction vs with
  | nil =>
    intro v curPtr rb _ _ hsp hx19 hx20 hx21 hx23 hw22 hx27 hx24 hx25 hsimd
    unfold ReachesAt
    rw [show RustVecU8SliceOwn m.Block curPtr .full [v] = RustVecU8Own m.Block curPtr .full v by
      dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]]
    have hx24' : rb.x24 = 1#64 := hx24
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (mdp_drop_vec_elem_3588 m a hpl hctx hrt hm hsp_al hfree hsp hx19 hx20 hx21 hx23 hw22 hx27 hx24' hx25 hsimd) ?_
    sym_open_inv as ⟨r1, hrsp, h19, h20, h21, h23, h22, h27, h24, h25, hs1⟩
    refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x24 hpl hctx mdpWin3558Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    have hr1 : r1 = { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := outerBuf,
                              x23 := w0, x27 := spF + 0x220#64, x24 := 1#64, x25 := curPtr + 8#64 } := by
      cases r1; dsimp only at hrsp h19 h20 h21 h23 h27 h24 h25 ⊢; rw [hrsp, h19, h20, h21, h23, h27, h24, h25]
    rw [hr1]; sym_steps 2; sym_branch hbeq
    exit_mdp_to ctx 0x35a0#64; sym_bind_regs r2
    exact reaches_finish_ex r2 ⟨rfl, rfl, rfl, rfl, rfl, h22, rfl, simdV10To15Eq_upd hs1⟩ (by sep_cancel)
  | cons v2 vs2 ih =>
    intro v curPtr rb hlen63 hbnd hsp hx19 hx20 hx21 hx23 hw22 hx27 hx24 hx25 hsimd
    unfold ReachesAt
    rw [show RustVecU8SliceOwn m.Block curPtr .full (v :: v2 :: vs2) =
      (RustVecU8Own m.Block curPtr .full v ∗ RustVecU8SliceOwn m.Block (curPtr + 24#64) .full (v2 :: vs2)) from rfl]
    let nRem := (v2 :: vs2).length
    have hx24' : rb.x24 = BitVec.ofNat 64 (nRem + 1) := hx24
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (mdp_drop_vec_elem_3588 m a hpl hctx hrt hm hsp_al hfree hsp hx19 hx20 hx21 hx23 hw22 hx27 hx24' hx25 hsimd) ?_
    sym_open_inv as ⟨r1, hrsp, h19, h20, h21, h23, h22, h27, h24, h25, hs1⟩
    refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x24 hpl hctx mdpWin3558Atom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    have hr1 : r1 = { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := outerBuf,
                              x23 := w0, x27 := spF + 0x220#64, x24 := BitVec.ofNat 64 (nRem + 1),
                              x25 := curPtr + 8#64 } := by
      cases r1; dsimp only at hrsp h19 h20 h21 h23 h27 h24 h25 ⊢; rw [hrsp, h19, h20, h21, h23, h27, h24, h25]
    rw [hr1]; sym_steps 2; sym_branch hbeq
    · exfalso
      have h1 := (ofNat64_eq_one_iff (n := nRem + 1)
        (by dsimp only [nRem, List.length_cons] at hlen63 ⊢; omega)).mp hbeq
      dsimp only [nRem, List.length_cons] at h1; omega
    · exit_mdp_to ctx 0x3588#64; sym_bind_regs r2
      have hx24_2 : r2.x24 = BitVec.ofNat 64 nRem :=
        ofNat64_sub_one (n := nRem + 1) (by omega) (by dsimp only [nRem, List.length_cons] at hlen63 ⊢; omega)
      have hx25_2 : r2.x25 = (curPtr + 24#64) + 8#64 := by dsimp only [r2]; bv_omega
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih v2 (curPtr + 24#64) r2 (by dsimp only [List.length_cons] at hlen63 ⊢; omega)
          (by dsimp only [List.length_cons] at hbnd ⊢; bv_omega)
          rfl rfl rfl rfl rfl h22 rfl hx24_2 hx25_2 (simdV10To15Eq_upd hs1)) ?_
      sym_open_inv as ⟨r3, p1, p2, p3, p4, p5, p6, p7, hs3⟩
      have hm_uninit : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) (24 * nRem)) =
          ptsToUninit curPtr (24 * (v :: v2 :: vs2).length) := by
        have h := ptsToUninit_add (addr := curPtr) (m := 24) (n := 24 * nRem)
          (by dsimp only [nRem, List.length_cons] at hbnd ⊢; omega)
        rw [show curPtr + BitVec.ofNat 64 24 = curPtr + 24#64 from rfl,
            show 24 + 24 * nRem = 24 * (v :: v2 :: vs2).length by dsimp only [nRem, List.length_cons]; omega] at h
        exact h.symm
      exact reaches_finish_ex r3 ⟨p1, p2, p3, p4, p5, p6, p7, hs3⟩ (by rw [← hm_uninit]; sep_cancel)

/-- Drops `SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr` (`+0x3558..+0x35bc`)
and returns `Poll::Ready(Err(spe))` via `mdp_exit_at_35bc`. -/
theorem mdp_drop_record_and_err_at_3558 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 208 + m.freeStackNeed ≤ rem)
    (ht40 : tail40.length = 40) (hsp : rb.sp = rb0.sp - 0xcf0#64)
    (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx23 : rb.x23 = w0)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE tail40 0) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0xe0 ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ ptsToUninit spF 0x380 ∗
        ptsTo (spF + 0x380#64) .full
          (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
        ptsToU32 (spF + 0x3a0#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
        ptsToUninit (spF + 0x3a4#64) 0x8dc ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsp_al : spF.toNat % 16 = 0 := by
    have hle : 0xcf0#64 ≤ rb0.sp := BitVec.le_def.mpr hf_le
    rw [BitVec.toNat_sub_of_le hle]; change (rb0.sp.toNat - 3312) % 16 = 0; omega
  dsimp only [SessionRecordRawOwn]; rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv
  have hcurr : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x356c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ OptSessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full curr ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs, ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧
          r1.x23 = w0 ∧ r1.x22.truncate 32 = word32OfBytesLE tail40 0 ∧ r1.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (a.futPtr + 0xf8#64) 344 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0 hpl hctx mdpWin3558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
    have _ := hsub
    have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64, x23 := w0 } := by
      cases rb; dsimp only at hsp hx19 hx20 hx27 hx23 ⊢; rw [hsp, hx19, hx20, hx27, hx23]
    rw [hr]
    cases curr with
    | none =>
      dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, hb344, hl336⟩; sym_steps 3; sym_branch hcmn
      exit_mdp_to ctx 0x356c#64; sym_bind_regs r1
      refine reaches_forget_u64 (a.futPtr + 0xf8#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((a.futPtr + 0xf8#64) + 8#64) 336 (by sep_frame; exact Entails.rfl) hl336 ?_
      refine reaches_merge_uninit_eq (a.futPtr + 0xf8#64) 8 336 344 rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, hw22, rfl, simdV10To15Eq_upd hsimd⟩ (by sep_cancel)
    | some sd =>
      dsimp only [OptSessionStructureOwn]
      have hpeek := sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd
      refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
      sym_open_inv as ⟨ssCap, ssRest, hss63⟩; sym_steps 3; sym_branch hcmn
      · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn)
      · have hrestore : (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
            ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗ SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd)) ⊢
            SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd := Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
        refine reaches_apply_sub hrestore (by sep_frame; exact Entails.rfl) ?_
        have _ := hno_ven mdpWin3558Atom.id 0x10; have _ := hsp_al; have _ := hrem
        have hfut_al8 : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by rcases ha with ⟨_, _, _, _, h16, hfb, _⟩; bv_omega
        have hfut_ne0 : a.futPtr + 0xf8#64 ≠ 0#64 := by rcases ha with ⟨_, _, _, _, _, hfb, _⟩; bv_omega
        sym_call (liftMdpAtomOk mdpWin3558Atom 0x3558 (handshake_drop_glue_session_structure_hrm_ok m (a.futPtr + 0xf8#64) sd pa sa hpl hctx hrt hm))
        have hcs := ‹CalleeSavedPreserved _ _›; exit_mdp_to ctx 0x356c#64; sym_bind_regs r1
        exact reaches_finish_ex r1 ⟨rfl, rfl, rfl, rfl, hw22, rfl,
          simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)⟩ (by sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hcurr ?_
  sym_open_inv as ⟨r1, hrsp, h19, h20, h23, h22, h27, hs1⟩
  have hprev : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x356c#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35bc#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗ m.Heap pa sa)
      (∃ₛ r3 : MachineRegs, ⌜r3.sp = spF ∧ r3.x19 = a.futPtr ∧ r3.x20 = a.pollSretPtr ∧
          r3.x23 = w0 ∧ r3.x22.truncate 32 = word32OfBytesLE tail40 0 ∧ r3.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 r3⌝ ∗
        regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit (a.futPtr + 0xe0#64) 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt; sym_open_inv [RustVecVecU8Own]
    have hr1 : r1 = { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := w0, x27 := spF + 0x220#64 } := by
      cases r1; dsimp only at hrsp h19 h20 h23 h27 ⊢; rw [hrsp, h19, h20, h23, h27]
    rw [hr1]
    have hsl : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x356c#64)
        (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35a0#64)
        (ctx ∗ regsOwn { r1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := w0, x27 := spF + 0x220#64 } ∗
          StackBelow spF rem ∗ ptsToU64 ((a.futPtr + 0xe0#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
          (if cap = 0 then emp else RustVecU8SliceOwn m.Block bufPtr .full prev ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
            m.Block bufPtr (24 * cap)) ∗ m.Heap pa sa)
        (∃ₛ r2 : MachineRegs, ⌜r2.sp = spF ∧ r2.x19 = a.futPtr ∧ r2.x20 = a.pollSretPtr ∧ r2.x21 = bufPtr ∧
            r2.x23 = w0 ∧ r2.x22.truncate 32 = word32OfBytesLE tail40 0 ∧ r2.x27 = spF + 0x220#64 ∧ SimdV10To15Eq rb0 r2⌝ ∗
          regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 ((a.futPtr + 0xe0#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((a.futPtr + 0xe0#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap)) ∗ m.Heap pa sa) := by
      unfold ReachesAt
      refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x14 hpl hctx mdpWin3558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub
      rw [show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega, show (a.futPtr + 0xe0#64) + 16#64 = a.futPtr + 0xf0#64 by bv_omega]
      cases prev with
      | nil =>
        dsimp only [List.length_nil, RustVecU8SliceOwn]; sym_steps 1; sym_branch hcbz0
        exit_mdp_to ctx 0x35a0#64; sym_bind_regs r2
        by_cases hc0 : cap = 0
        · subst hc0; simp only [↓reduceIte]
          exact reaches_finish_ex r2 ⟨rfl, rfl, rfl, rfl, rfl, h22, rfl, simdV10To15Eq_upd hs1⟩ (by sep_cancel)
        · simp only [hc0, ↓reduceIte, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
          exact reaches_finish_ex r2 ⟨rfl, rfl, rfl, rfl, rfl, h22, rfl, simdV10To15Eq_upd hs1⟩ (by sep_cancel)
      | cons v vs =>
        have hlen_c : (v :: vs).length = vs.length + 1 := rfl
        have hc_ne : cap ≠ 0 := by omega
        simp only [hc_ne, ↓reduceIte]; sym_steps 1; sym_branch hcbz0
        · exfalso; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz0; omega
        · sym_steps 2; exit_mdp_to ctx 0x3588#64; sym_bind_regs rPre
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
            (mdp_drop_vec_slice_3588 m a hpl hctx hrt hm hsp_al (by omega) vs v bufPtr rPre
              (by omega) (by omega) rfl rfl rfl rfl rfl h22 rfl rfl rfl (simdV10To15Eq_upd hs1)) ?_
          sym_open_inv as ⟨r2, p1, p2, p3, p4, p5, p6, p7, hs2⟩
          refine reaches_merge_uninit bufPtr (24 * (v :: vs).length) (24 * (cap - (v :: vs).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show 24 * (v :: vs).length + 24 * (cap - (v :: vs).length) = 24 * cap by omega]
          exact reaches_finish_ex r2 ⟨p1, p2, p3, p4, p5, p6, p7, hs2⟩ (by sep_cancel)
    refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hsl ?_
    sym_open_inv as ⟨r2, q1, q2, q3, q4, q5, q6, q7, hs2⟩
    refine reaches_with_mdpSub mdpWin3558Atom 0x3558 0x48 hpl hctx mdpWin3558Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
    have _ := hsub
    have hr2 : r2 = { r2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := bufPtr, x23 := w0, x27 := spF + 0x220#64 } := by
      cases r2; dsimp only at q1 q2 q3 q4 q5 q7 ⊢; rw [q1, q2, q3, q4, q5, q7]
    rw [hr2]; sym_steps 1; sym_branch hcbzC
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzC
      subst hc0; simp only [↓reduceIte]; exit_mdp_to ctx 0x35bc#64; sym_bind_regs r3
      refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      exact reaches_finish_ex r3 ⟨rfl, rfl, rfl, rfl, q6, rfl, simdV10To15Eq_upd hs2⟩ (by sep_cancel)
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbzC
      simp only [hc_ne, ↓reduceIte]; sym_steps 4; have _ := hno_ven mdpWin3558Atom.id 0x60; have _ := hsp_al; have _ := hrem
      sym_call (liftMdpSymOk mdpWin3558Atom 0x3558 (dealloc_no_refund_in_hrm_ctx m bufPtr (24 * cap) pa sa hpl hrt hm))
      have hcs := ‹CalleeSavedPreserved _ _›; exit_mdp_to ctx 0x35bc#64; sym_bind_regs r3
      refine reaches_forget_vecHdr24 (a.futPtr + 0xe0#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      exact reaches_finish_ex r3 ⟨rfl, rfl, rfl, rfl, q6, rfl,
        simdV10To15Eq_upd (simdV10To15Eq_step hs2 hcs)⟩ (by sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hprev ?_
  sym_open_inv as ⟨r3, u1, u2, u3, u4, u5, u6, hs3⟩
  sep_rw [merge_uninit_eq a.futPtr 0xe0 24 0xf8,
          merge_uninit_eq a.futPtr 0xf8 344 0x250,
          merge_uninit_eq a.futPtr 0x250 0x70 0x2c0]
  exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (mdp_exit_at_35bc m a (rb := r3) (optPt := none) (Frame := m.Heap pa sa ∗ Frame) hpl hctx ha hsp0 hf_le ht40
      u1 u2 u3 u6 u4 u5 hs3 (Entails.trans (by sep_perm) hwand))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
