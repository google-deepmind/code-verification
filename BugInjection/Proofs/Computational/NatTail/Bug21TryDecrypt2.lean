/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import GeneratedLean.CliAtoms

/-!
# `Natural/Bug21` Mutated `try_decrypt_with_state<Coins>` — Stage 2 & Top-Level Proof

Proves Stage 2 (`+0x6f8 → +0x880 → +0x9ac → +0xa44 → +0xad8 → +0x3d4 → +0x44c (SIGABRT)`)
and combines it with `Bug21TryDecrypt1.bug21_td_stage1_ok` to export the full `AbiCallOk`
contract `bug21_ratchet_try_decrypt_ok` on `bug21TryDecryptAtom`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsTo_append ptsTo_nil ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType
)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt OptSenderChainAt
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  VecProtoMessageKeyOwn RatchetStateOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliRatchetDecryptLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn CreateChainResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_ne)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp reaches_pure_4th reaches_contradict_false memcpy_in_rd
  reloc_optChainKey reloc_protoChain ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_chain_rd_ok)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (evalIsSelfSend)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (hs_x25519Pubkey_len)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecryptSubAtoms (
  bug21TryDecryptAtom bug21DropChainAtomId bug21FmtWriteVtAtomId
  b21Win03d4Atom b21Win03d4Atom_ok
  b21Win06f8Atom b21Win06f8Atom_ok
  b21Win0880Atom b21Win0880Atom_ok
  b21Win09acAtom b21Win09acAtom_ok
  b21Win0a44Atom b21Win0a44Atom_ok
  b21Win0ad8Atom b21Win0ad8Atom_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt1 (
  Bug21TryDecryptDom bug21TdPhys bug21TdSlots bug21TdStack bug21TryDecryptSpec
  Bug21TryDecryptPlacement Bug21TryDecryptCtx b21_ctx_rd
  liftB21SymOk liftB21AtomOk reaches_with_b21Sub reaches_exit_b21Sub
  reaches_forget_ptsTo
  b21_ptsTo_join b21_ptsTo_split2 b21_word_of_readSlice_32 b21_word_of_readSlice_64
  b21_word_of_readSlice_128 b21_word64_readSlice_sub b21_word128_readSlice_sub
  b21_byte_of_readSlice_1 b21_ldp_stp_q_32 b21_ldr_str_q_16 b21_trunc8_zext64
  bug21_td_stage1_ok
)

/-! ## 1. Stage 2 Pure & Separation Helpers -/

private theorem rd_ctx_coins_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans h (by unfold CliRatchetDecryptLoadedCtx CliMainCoreLoadedCtx; sep_cancel)

private theorem b21_list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

private theorem b21_ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsToU8 (p + 31#64) .full (bs.getD 31 0#8)) := by
  dsimp only [ptsToU8]
  rw [b21_ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      b21_ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using b21_list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact b21_list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

private theorem b21_and32_0xf8_clamp (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) =
      b &&& 0xf8#8 := by
  revert b; decide

private theorem b21_bfm32_0_5_clamp (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
        BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem b21_clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8))
    (h32 : raw.length = 32) :
    (ptsToU8 p .full (raw.getD 0 0#8 &&& 0xf8#8) ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30) ∗
      ptsToU8 (p + 31#64) .full ((raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8)) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  dsimp only [ptsToU8]
  rw [← sepConj_assoc,
      b21_ptsTo_join (by simp) (by simp [h32]),
      b21_ptsTo_join (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take, List.getElem_drop, show 1 + (i - 1) = i by omega,
        List.Vector.set, List.Vector.toList, List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem b21_coinsDraw_32 {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

private theorem b21_prevCtr_csinc (idx : BitVec 32) :
    idx - BitVec.truncate 32
      (if (idx == BitVec.truncate 32 0#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · simp [beq_eq_false_iff_ne.mpr hz]

private theorem b21_reassemble_32_rk (bs : List (BitVec 8)) (h : bs.length = 32) :
    (bs.take 4) ++ (bs.drop 4).take 8 ++ (bs.drop 12).take 16 ++ (bs.drop 28).take 4 = bs := by
  simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq h)]

private theorem b21_reassemble_36_ck (bs : List (BitVec 8)) (h : bs.length = 36) :
    (bs.take 16) ++ (bs.drop 16).take 4 ++ (bs.drop 20).take 16 = bs := by
  simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq h)]

private theorem b21_split_ck36 (p : BitVec 64) (ck : ChainKey) (hbnd : p.toNat + 36 ≤ 2 ^ 64) :
    ptsTo p .full (keyToBytes32 ck.key ++ leBytes32 ck.index) ⊢ ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hi4 : (leBytes32 ck.index).length = 4 := by simp [leBytes32]
  rw [ptsTo_append (by omega), hk32]
  dsimp only [ChainKeyAt, ptsToU32]
  rw [pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

private theorem b21_ldp_stp_q_32_direct {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  simpa [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq h)] using b21_ldp_stp_q_32 h

private theorem b21_word_of_readSlice_32_n {bs : List (BitVec 8)} {n off : Nat}
    (h : bs.length = n) (h4 : off + 4 ≤ n) :
    leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0) = (bs.drop off).take 4 := by
  have hl : (AtomSep.Pure.readSlice bs off 4).length = 4 := by simp [AtomSep.Pure.readSlice, h]; omega
  have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := AtomSep.Pure.readSlice bs off 4) (off := 0) (by omega)
  simpa [AtomSep.Pure.readSlice, List.take_take, Nat.min_self] using this

private theorem reaches_drop_dead {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P D : SepProp} (h : Reaches onExit pc P (fun _ => ⌜False⌝)) :
    Reaches onExit pc (P ∗ D) (fun _ => ⌜False⌝) :=
  Reaches.mono_post (fun _ => AtomSep.pure_sepConj_elim_left False.elim) (Reaches.frame D h)

/-- Destination-independent relocation for `ProtoChainSliceOwn` (needed across `RawVec::grow_one`). -/
private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun dst _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_pair {P1 P2 : BitVec 64 → SepProp} {n1 n2 : Nat}
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) (hn : n1 + n2 ≤ 2 ^ 64) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src
  refine Entails.trans (AtomSep.sepConj_mono (h1 src) (h2 (src + BitVec.ofNat 64 n1))) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hl1, hw1⟩ => ?_
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hl2, hw2⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  have hlen : (bs1 ++ bs2).length = n1 + n2 := by simp [hl1, hl2]
  have hw : ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
      (ptsTo dst .full (bs1 ++ bs2) ∗ (B1 ∗ B2) ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)) := by
    intro dst hdst
    rw [ptsTo_append (by omega), hl1]
    have hd1 : dst.toNat + n1 ≤ 2 ^ 64 := by omega
    have hd2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · have hn1_lt : n1 < 2 ^ 64 := by omega
        have hsum_lt : dst.toNat + n1 < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt, Nat.mod_eq_of_lt hsum_lt]; omega
    refine Entails.trans (by sep_perm) (AtomSep.sepConj_mono (hw1 dst hd1) (hw2 _ hd2))
  rw [pure_eq_emp ⟨hlen, hw⟩, emp_sepConj, ptsTo_append (by omega), hl1]; sep_perm

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  intro src
  conv_lhs => unfold RustVecU8Own; simp only [↓reduceIte]
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4⟩ => ?_
  let hdr := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 bs.length)
  let B := if cap = 0 then emp else
    ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap
  have hhdr_len : hdr.length = 24 := by simp [hdr, leBytes64]
  have hhdr_eq : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo p .full hdr := by
    intro p; dsimp only [ptsToU64, hdr]
    rw [← sepConj_assoc, b21_ptsTo_join (by simp [leBytes64]) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]) (by simp [leBytes64])]
  refine Entails.trans ?_ (sepExists_intro _ hdr)
  refine Entails.trans ?_ (sepExists_intro _ B)
  have hw : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdr ∗ B ⊢ RustVecU8Own block dst .full bs) := by
    intro dst hdst; unfold RustVecU8Own; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4⟩, emp_sepConj, ← hhdr_eq dst]; sep_perm
  rw [pure_eq_emp ⟨hhdr_len, hw⟩, emp_sepConj, ← hhdr_eq src]; sep_perm

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp)
    (mks : List LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  intro src
  conv_lhs => unfold VecProtoMessageKeyOwn; simp only [↓reduceIte]
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let hdr := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 mks.length)
  let B := if cap = 0 then emp else
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoMessageKeySliceOwn block buf .full mks ∗
    ptsToUninit (buf + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
    block buf (104 * cap)
  have hhdr_len : hdr.length = 24 := by simp [hdr, leBytes64]
  have hhdr_eq : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 mks.length)) = ptsTo p .full hdr := by
    intro p; dsimp only [ptsToU64, hdr]
    rw [← sepConj_assoc, b21_ptsTo_join (by simp [leBytes64]) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]) (by simp [leBytes64])]
  refine Entails.trans ?_ (sepExists_intro _ hdr)
  refine Entails.trans ?_ (sepExists_intro _ B)
  have hw : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full hdr ∗ B ⊢ VecProtoMessageKeyOwn block dst .full mks) := by
    intro dst hdst; unfold VecProtoMessageKeyOwn; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4, h5, h6⟩, emp_sepConj, ← hhdr_eq dst]; sep_perm
  rw [pure_eq_emp ⟨hhdr_len, hw⟩, emp_sepConj, ← hhdr_eq src]; sep_perm

private theorem ireloc_optCk (block : BitVec 64 → Nat → SepProp)
    (opt : Option LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  intro src
  cases opt with
  | none =>
    unfold OptProtoChainKeyOwn
    refine sepExists_elim fun tail24 => pure_sepConj_elim_left fun ⟨_, h24⟩ => ?_
    let raw := leBytes64 LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord ++ tail24
    have hlen : raw.length = 32 := by simp [raw, leBytes64, h24]
    have heq : ∀ p : BitVec 64,
        (ptsToU64 p .full LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord ∗
          ptsTo (p + 8#64) .full tail24) = ptsTo p .full raw := by
      intro p; dsimp only [ptsToU64, raw]
      rw [b21_ptsTo_join (by simp [leBytes64]) (by simp [leBytes64, h24])]
    refine Entails.trans ?_ (sepExists_intro _ raw)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    have hw : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo dst .full raw ∗ emp ⊢ OptProtoChainKeyOwn block dst .full none) := by
      intro dst hdst; rw [sepConj_emp]; unfold OptProtoChainKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ tail24)
      rw [pure_eq_emp ⟨hdst, h24⟩, emp_sepConj, ← heq dst]; exact Entails.rfl
    rw [pure_eq_emp ⟨hlen, hw⟩, emp_sepConj, sepConj_emp, ← heq src]; exact Entails.rfl
  | some ck =>
    unfold OptProtoChainKeyOwn
    refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun ⟨_, hp4⟩ => ?_
    have hp := ireloc_pair (ireloc_vecU8 block ck.key)
      (ireloc_pair (ireloc_ptsTo (leBytes32 ck.index)) (ireloc_ptsTo pad4) (by simp [leBytes32, hp4]))
      (by simp [leBytes32, hp4]) src
    have h32 : 24 + ((leBytes32 ck.index).length + pad4.length) = 32 := by simp [leBytes32, hp4]
    have hcongr : ∀ p : BitVec 64,
        (RustVecU8Own block p .full ck.key ∗
          (ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
            ptsTo ((p + 24#64) + BitVec.ofNat 64 (leBytes32 ck.index).length) .full pad4)) =
        (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
          ptsTo (p + 28#64) .full pad4) := by
      intro p; dsimp only [ptsToU32]
      rw [show (leBytes32 ck.index).length = 4 by simp [leBytes32], BitVec.add_assoc]; sep_perm
    rw [← hcongr src]
    refine Entails.trans hp ?_
    refine sepExists_elim fun bs => sepExists_elim fun B => pure_sepConj_elim_left fun ⟨hl, hw⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ B)
    have hw2 : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ B ⊢ OptProtoChainKeyOwn block dst .full (some ck)) := by
      intro dst hdst
      refine Entails.trans (hw dst (by omega)) ?_
      dsimp only; rw [hcongr dst]
      unfold OptProtoChainKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      rw [pure_eq_emp ⟨hdst, hp4⟩, emp_sepConj]; exact Entails.rfl
    rw [pure_eq_emp ⟨hl.trans h32, hw2⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  intro src
  have hp := ireloc_pair (ireloc_vecU8 block ch.senderRatchetKey)
    (ireloc_pair (ireloc_vecU8 block ch.senderRatchetKeyPrivate)
      (ireloc_pair (ireloc_vecMk block ch.messageKeys)
        (ireloc_optCk block ch.chainKey) (by decide)) (by decide)) (by decide) src
  have hcongr : ∀ p : BitVec 64,
      (RustVecU8Own block p .full ch.senderRatchetKey ∗
        (RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
          (VecProtoMessageKeyOwn block ((p + 24#64) + 24#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn block (((p + 24#64) + 24#64) + 24#64) .full ch.chainKey))) =
      (RustVecU8Own block p .full ch.senderRatchetKey ∗
        RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) := by
    intro p; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold ProtoChainOwn; refine pure_sepConj_elim_left fun _ => ?_
  rw [← hcongr src]; refine Entails.trans hp ?_
  refine sepExists_elim fun bs => sepExists_elim fun B => pure_sepConj_elim_left fun ⟨hl, hw⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ B)
  have hw2 : ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ B ⊢ ProtoChainOwn block dst .full ch) := by
    intro dst hdst
    refine Entails.trans (hw dst hdst) ?_
    dsimp only; rw [hcongr dst]; unfold ProtoChainOwn
    rw [pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl
  rw [pure_eq_emp ⟨hl, hw2⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (chs : List ProtoChainData), 104 * chs.length ≤ 2 ^ 64 →
      IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length)
  | [], _ => by
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
    refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by simp [ptsTo_nil]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | ch :: rest, hle => by
    have hrest : 104 * rest.length ≤ 2 ^ 64 := by simp at hle; omega
    have hp := ireloc_pair (ireloc_protoChain block ch)
      (ireloc_protoChainSlice block rest hrest) (by simp at hle; omega)
    have hlen : 104 + 104 * rest.length = 104 * (ch :: rest).length := by simp; omega
    rw [hlen] at hp; exact hp

/-! ## 2. Stage 2b (`+0xa68 → +0x44c` SIGABRT) & Stage 2 (`+0x6f8 → +0x44c` SIGABRT) -/

set_option maxHeartbeats 1600000 in
/-- Post-`grow_one` tail of Stage 2 (`+0xa68 → +0x44c` SIGABRT): pushes `newCh` onto `receiverChains`
(`5 → 6`), deallocates `serPtr`, immediately pops & drops `newCh` via `Natural/Bug21`'s `pop()` bug
(`6 → 5`), writes `newSenderChain` into `RatchetState`, formats `senderAddr`, and calls
`RatchetState::consume_message_key` on `rsPopped`, diverging cleanly to `⌜False⌝`. -/
private theorem bug21_td_stage2b_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : Bug21TryDecryptPlacement pl) (hctx : ctx ⊢ Bug21TryDecryptCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sext : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (senderPtr smPtr sp serPtr copyPtr rcBuf' : BitVec 64)
    (dqS dqSm : Dfrac)
    (sm : SignalMessage) (msgType : MessageType) (msgTypeW32 : BitVec 32)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk2Bs : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (clamped : List.Vector (BitVec 8) 32) (padRs4 ckPb32 : List (BitVec 8))
    (rcCap' pa3 sa3 capRem : Nat) (rbG : MachineRegs)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x5b0 ≤ 2 ^ 64)
    (hcap_rem : Nat.max 1184 (Nat.max (48 + m.mallocStackNeed) (Nat.max (48 + m.freeStackNeed) pops.callStack)) ≤ capRem)
    (hsn_len : senderName.length ≤ 1048576)
    (hmt8 : msgTypeW32.truncate 8 = messageTypeByte msgType)
    (hrc5 : tr.ratchet.receiverChains.length = 5)
    (_hrk2_len : rk2Bs.length = 32) (hpadRs4 : padRs4.length = 4) (hckPb_len : ckPb32.length = 32)
    (hcp_ne : copyPtr ≠ 0#64) (hcp_bnd : copyPtr.toNat + 33 ≤ 2 ^ 64)
    (hser_ne : serPtr ≠ 0#64)
    (hgt5 : 5 < rcCap') (hlt' : rcCap' < 2 ^ 63) (hmul' : 104 * rcCap' < 2 ^ 63)
    (hne' : rcBuf' ≠ 0#64) (hal' : rcBuf'.toNat % 8 = 0) (hbnd' : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64)
    (hpa3 : pops.callPhys + pops.consumeMkPhys ≤ pa3)
    (hsa3 : pops.callSlots + pops.consumeMkSlots ≤ sa3)
    (hallowCmk : pops.allowConsumeMk)
    (hchOk : CryptoVerification.SessionModel.ChainsOk
      { tr.ratchet with
        rootKey := bytesToKey32 rk2Bs
        senderChain := some ⟨⟨⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩, ⟨clamped⟩⟩, sendCk⟩
        previousCounter := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 })
    (hmf_le : tr.ratchet.maxForwardJumps ≤ 25000)
    (hcmkDom : pops.consumeMkDom sm.senderRatchetKey recvCk sm.counter msgType
      { tr.ratchet with
        rootKey := bytesToKey32 rk2Bs
        senderChain := some ⟨⟨⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩, ⟨clamped⟩⟩, sendCk⟩
        previousCounter := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 })
    (hcmkPanic : (pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType
      { tr.ratchet with
        rootKey := bytesToKey32 rk2Bs
        senderChain := some ⟨⟨⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩, ⟨clamped⟩⟩, sendCk⟩
        previousCounter := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 }).1 =
      .error .panic)
    (hg_sp : rbG.sp = sp) (hg_x29 : rbG.x29 = sp + 0x550#64)
    (hg_x22 : rbG.x22 = smPtr) (hg_x23 : rbG.x23 = sp + 0x2c0#64)
    (hg_x24 : rbG.x24 = 5#64) (hg_x25 : rbG.x25 = sp + 0x190#64)
    (hg_x26 : rbG.x26 = copyPtr)
    (hg_x27 : rbG.x27.truncate 32 =
      word32OfBytesLE (AtomSep.Pure.readSlice (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index) 16 4) 0)
    (hg_x28 : rbG.x28 = 33#64) :
    let oldChs : List ProtoChainData := tr.ratchet.receiverChains.map .ofReceiverChain
    let newPriv : PrivateKey := ⟨clamped⟩
    let prevCtr : BitVec 32 := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let rck36 : List (BitVec 8) := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
    let sck36 : List (BitVec 8) := keyToBytes32 sendCk.key ++ leBytes32 sendCk.index
    Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id + 0xa68#64)
      (ctx ∗ regsOwn rbG ∗ StackBelow sp capRem ∗
        ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 rcCap') ∗
        ptsToU64 (sp + 0x40#64) .full rcBuf' ∗
        ptsToU64 (sp + 0x48#64) .full 5#64 ∗
        ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
        ptsToUninit (rcBuf' + 520#64) (104 * (rcCap' - 5)) ∗
        m.Block rcBuf' (104 * rcCap') ∗
        ptsTo (sp + 0x190#64) .full ckPb32 ∗
        (ptsTo (sp + 0x1d8#64) .full ckPb32 -∗
          OptProtoChainKeyOwn m.Block (sp + 0x1d8#64) .full (some (.ofChainKey recvCk))) ∗
        ptsToUninit (sp + 0x1b0#64) 40 ∗
        ptsToUninit (sp + 0x1d8#64) 0x1e8 ∗
        ptsToU64 (sp + 8#64) .full serPtr ∗
        ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
        ptsTo copyPtr .full sm.senderRatchetKey.serialize ∗ m.Block copyPtr 33 ∗
        ptsToU32 (sp + 0x10#64) .full (word32OfBytesLE (AtomSep.Pure.readSlice sck36 16 4) 0) ∗
        ptsToU32 (sp + 0x1c#64) .full msgTypeW32 ∗
        ptsToU32 (sp + 0x28#64) .full sm.counter ∗
        ptsToU64 (sp + 0x30#64) .full senderPtr ∗
        ptsToUninit (sp + 0x50#64) 0x64 ∗
        ptsToU32 (sp + 0xb4#64) .full oldSc.chainKey.index ∗
        ptsTo (sp + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
        ptsToU64 (sp + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (sp + 0xe0#64) .full prevCtr ∗
        ptsTo (sp + 0xe4#64) .full padRs4 ∗
        ChainKeyAt (sp + 0x3c0#64) .full recvCk ∗
        ptsTo (sp + 0x460#64) .full (x25519Pubkey clamped.toList) ∗
        PrivateKeyAt (sp + 0x480#64) .full newPriv ∗
        ptsTo (sp + 0x4d0#64) .full ((rck36.drop 20).take 16 ++ (rck36.drop 0).take 16) ∗
        ptsTo (sp + 0x4f0#64) .full ((sck36.drop 20).take 16 ++ (sck36.drop 0).take 16) ∗
        ptsToUninit (sp + 0x510#64) 32 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        m.Heap pa3 sa3 ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  dsimp only
  let oldChs : List ProtoChainData := tr.ratchet.receiverChains.map .ofReceiverChain
  let newPriv : PrivateKey := ⟨clamped⟩
  let newPub : PublicKey := ⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩
  let prevCtr : BitVec 32 := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
  let rsPopped : RatchetState :=
    { tr.ratchet with
      rootKey := bytesToKey32 rk2Bs
      senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
      previousCounter := prevCtr }
  let rck36 : List (BitVec 8) := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
  let sck36 : List (BitVec 8) := keyToBytes32 sendCk.key ++ leBytes32 sendCk.index
  have hold_len : oldChs.length = 5 := by simp [oldChs, hrc5]
  have hcl_len : clamped.toList.length = 32 := clamped.toList_length
  have hser_len : sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sm.senderRatchetKey.bytes.toList_length]
  have hrck36_len : rck36.length = 36 := by simp [rck36, keyToBytes32, leBytes32]
  have hsck36_len : sck36.length = 36 := by simp [sck36, keyToBytes32, leBytes32]
  have hsp_off : ∀ (off len : Nat), 0 < len ∧ off + len ≤ 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len ⟨hpos, hle⟩
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hsp_al8 : ∀ (off : Nat), off % 8 = 0 → off < 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hle
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hrbG : rbG = { rbG with
      sp := sp, x29 := sp + 0x550#64, x22 := smPtr, x23 := sp + 0x2c0#64,
      x24 := 5#64, x25 := sp + 0x190#64, x26 := copyPtr, x28 := 33#64 } := by
    cases rbG; dsimp only at *; subst hg_sp hg_x29 hg_x22 hg_x23 hg_x24 hg_x25 hg_x26 hg_x28; rfl
  rw [hrbG]
  have _ := hsp_off 0x190 0x58 (by omega)
  have _ := hsp_al8 0x190 (by decide) (by omega)
  have _ := hsp_off 0x3c0 24 (by omega)
  have _ := hsp_al8 0x3c0 (by decide) (by omega)
  have _ := hsp_off 0x510 24 (by omega)
  have _ := hsp_al8 0x510 (by decide) (by omega)
  -- Enter Window 9 at local offset `0x24` (`+0xa68`)!
  refine reaches_with_b21Sub b21Win0a44Atom 0xa44 0x24 hpl hctx b21Win0a44Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode9 hven9 => ?_
  have _ := hcode9
  have _ := hven9 b21Win0a44Atom.id 0x74
  -- Split 104 B push slot `[rcBuf' + 520 .. rcBuf' + 624)` off `ptsToUninit (rcBuf' + 520) (104 * (rcCap' - 5))`!
  have hpush_split : ptsToUninit (rcBuf' + 520#64) (104 * (rcCap' - 5)) =
      (ptsToUninit (rcBuf' + 520#64) 104 ∗
       ptsToUninit (rcBuf' + 624#64) (104 * (rcCap' - 6))) := by
    rw [show 104 * (rcCap' - 5) = 104 + 104 * (rcCap' - 6) by omega,
        ptsToUninit_add (by omega), show (rcBuf' + 520#64) + 104#64 = rcBuf' + 624#64 by bv_omega]
  rw [hpush_split]
  sym_steps to 0x74
  -- Reclaim `serPtr` (33 B) and call `dealloc_no_refund_in_rt_ctx`!
  refine reaches_forget_ptsTo serPtr sm.senderRatchetKey.serialize 33 hser_len
    (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftB21SymOk b21Win0a44Atom 0xa44
    (dealloc_no_refund_in_rt_ctx m serPtr 33 pa3 sa3 hpl.hrm.runtime sext.runtimeCtx hm))
  sym_steps
  -- Exit Window 9 at `+0xae0` (`6 ≥ 6`, `b.lo` NOT taken, `b +0xae0`!)
  refine reaches_exit_b21Sub b21Win0a44Atom 0xa44 0xae0#64 ?_
  -- Reclaim dead `ckPb32` at `sp+0x190..0x1b0` + `40` B + `32` B from `sp+0x1d8..0x1f8` -> `ptsToUninit (sp+0x190) 104`!
  refine reaches_forget_ptsTo (sp + 0x190#64) ckPb32 32 hckPb_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 32 40 (by decide)
    (by rw [show (sp + 0x190#64) + 32#64 = sp + 0x1b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hseg_1d8 := ptsToUninit_eq_segments (base := sp + 0x1d8#64)
    [32, 0xb8, 16, 16, 36, 0x0c, 0x50, 0x70] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg_1d8
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg_1d8
  rw [hseg_1d8]
  refine reaches_merge_uninit (sp + 0x190#64) 72 32 (by decide)
    (by rw [show (sp + 0x190#64) + 72#64 = sp + 0x1d8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
    BitVec.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
  -- Join the 104 bytes written into `[rcBuf' + 520 .. rcBuf' + 624)` cleanly!
  have hck0 := b21_word_of_readSlice_128 hckPb_len (off := 0) (by omega)
  have hck1 := b21_word_of_readSlice_128 hckPb_len (off := 16) (by omega)
  rw [hck0, hck1]
  have hck_join :
      (ptsTo (rcBuf' + 592#64) .full ((ckPb32.drop 0).take 16) ∗
       ptsTo (rcBuf' + 608#64) .full ((ckPb32.drop 16).take 16)) =
      ptsTo (rcBuf' + 592#64) .full ckPb32 := by
    rw [b21_ptsTo_join (by simp [hckPb_len]; try bv_omega) (by simp [hckPb_len])]
    simp only [List.drop_zero,
      List.take_of_length_le (show (ckPb32.drop 16).length ≤ 16 by simp [hckPb_len]),
      List.take_append_drop]
  have hraw104_join :
      (ptsTo (rcBuf' + 520#64) .full (leBytes64 33#64 ++ leBytes64 copyPtr) ∗
       ptsTo (rcBuf' + 536#64) .full (leBytes64 33#64 ++ leBytes64 0#64) ∗
       ptsTo (rcBuf' + 552#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
       ptsTo (rcBuf' + 568#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
       ptsTo (rcBuf' + 584#64) .full (leBytes64 0#64) ∗
       ptsTo (rcBuf' + 592#64) .full ckPb32) =
      ptsTo (rcBuf' + 520#64) .full
        (leBytes64 33#64 ++ leBytes64 copyPtr ++ leBytes64 33#64 ++
         leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++
         leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ ckPb32) := by
    repeat rw [← sepConj_assoc]
    rw [b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64, hckPb_len])]
    simp only [List.append_assoc]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hck_join))) ?_
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hraw104_join))) ?_
  let rawCh104 := leBytes64 33#64 ++ leBytes64 copyPtr ++ leBytes64 33#64 ++
    leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++
    leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ ckPb32
  have hraw104_len : rawCh104.length = 104 := by simp [rawCh104, leBytes64, hckPb_len]
  -- Window 10: b21Win0ad8Atom (starting at local offset `0x8` = `+0xae0`!)
  refine reaches_with_b21Sub b21Win0ad8Atom 0xad8 0x8 hpl hctx b21Win0ad8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode10 hven10 => ?_
  have _ := hcode10
  have _ := hven10 b21Win0ad8Atom.id 0x60
  -- Step `+0xae0..+0xb38` (`pop()`, copy 104 B to `sp+0x190`, `cmn x10, #1` NOT taken!)
  sym_steps to 0x58
  sym_branch hcmn
  · exfalso
    have h33 : BitVec.extractLsb' 0 64 (copyPtr ++ 33#64) = 33#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
        Bool.true_and, Nat.zero_add, ↓reduceIte]
    rw [h33] at hcmn; exact absurd hcmn (by decide)
  sym_steps to 0x60
  -- Reclaim `[rcBuf' + 520 .. rcBuf' + 624)` and re-pack `VecProtoChainOwn (sp + 0x38)`!
  refine reaches_forget_ptsTo (rcBuf' + 520#64) rawCh104 104 hraw104_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rcBuf' + 520#64) 104 (104 * (rcCap' - 6)) (by omega)
    (by rw [show (rcBuf' + 520#64) + 104#64 = rcBuf' + 624#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hrepack_vec :
      (ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 rcCap') ∗
       ptsToU64 (sp + 0x40#64) .full rcBuf' ∗
       ptsToU64 (sp + 0x48#64) .full 5#64 ∗
       ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
       ptsToUninit (rcBuf' + 520#64) (104 + 104 * (rcCap' - 6)) ∗
       m.Block rcBuf' (104 * rcCap')) ⊢
      VecProtoChainOwn m.Block (sp + 0x38#64) .full oldChs := by
    unfold VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ rcCap')
    refine Entails.trans ?_ (sepExists_intro _ rcBuf')
    have hne0' : rcCap' ≠ 0 := by omega
    rw [hold_len, pure_eq_emp ⟨hsp_off 0x38 24 (by omega), by omega, hlt', hmul',
          hne', hal', hbnd'⟩, emp_sepConj]
    simp only [hne0', ↓reduceIte, show 104 * 5 = 520 from rfl,
      show 104 * (rcCap' - 5) = 104 + 104 * (rcCap' - 6) by omega,
      BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hrepack_vec)) ?_
  -- Pack `ProtoChainOwn m.Block (sp + 0x190#64) .full newCh` for `drop_glue<Chain>`!
  let newCh : ProtoChainData :=
    { senderRatchetKey := sm.senderRatchetKey.serialize
      senderRatchetKeyPrivate := []
      messageKeys := []
      chainKey := some (.ofChainKey recvCk) }
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_mix :
      leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ AtomSep.Pure.readSlice ckPb32 0 8) 0) =
        leBytes64 0#64 ++ ckPb32.take 8 := by
    have hl : (leBytes64 0#64 ++ ckPb32.take 8).length = 16 := by simp [leBytes64, hckPb_len]
    have := AtomSep.Pure.leBytes128_word128OfBytesLE
      (xs := leBytes64 0#64 ++ ckPb32.take 8) (off := 0) (by omega)
    simpa [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hl)] using this
  rw [AtomSep.Pure.leBytes128_append64 copyPtr 33#64,
      show leBytes128 33#128 = leBytes64 33#64 ++ leBytes64 0#64 by decide,
      show leBytes128 1#128 = leBytes64 1#64 ++ leBytes64 0#64 by decide,
      show leBytes128 147573952589676412928#128 = leBytes64 0#64 ++ leBytes64 8#64 by decide,
      hck_mix,
      b21_word_of_readSlice_128 hckPb_len (off := 8) (by omega),
      b21_word_of_readSlice_64 hckPb_len (off := 24) (by omega)]
  have hjoin_ch190 :
      (ptsTo (sp + 0x190#64) .full (leBytes64 33#64 ++ leBytes64 copyPtr) ∗
       ptsTo (sp + 0x1a0#64) .full (leBytes64 33#64 ++ leBytes64 0#64) ∗
       ptsTo (sp + 0x1b0#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
       ptsTo (sp + 0x1c0#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
       ptsTo (sp + 0x1d0#64) .full (leBytes64 0#64 ++ ckPb32.take 8) ∗
       ptsTo (sp + 0x1e0#64) .full ((ckPb32.drop 8).take 16) ∗
       ptsTo (sp + 0x1f0#64) .full ((ckPb32.drop 24).take 8)) =
      ptsTo (sp + 0x190#64) .full rawCh104 := by
    dsimp only [rawCh104]
    repeat rw [← sepConj_assoc]
    rw [b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64]),
        b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64, hckPb_len]),
        b21_ptsTo_join (by simp [leBytes64, hckPb_len]; try bv_omega) (by simp [leBytes64, hckPb_len]),
        b21_ptsTo_join (by simp [leBytes64, hckPb_len]; try bv_omega) (by simp [leBytes64, hckPb_len])]
    refine congrArg (ptsTo (sp + 0x190#64) .full) ?_
    have hck3 : ckPb32.take 8 ++ (ckPb32.drop 8).take 16 ++ (ckPb32.drop 24).take 8 = ckPb32 := by
      simp only [← List.take_add, Nat.reduceAdd, List.take_of_length_le (Nat.le_of_eq hckPb_len)]
    simp only [List.append_assoc,
      show ckPb32.take 8 ++ ((ckPb32.drop 8).take 16 ++ (ckPb32.drop 24).take 8) = ckPb32 by
        simpa [List.append_assoc] using hck3]
  have hpack_newCh :
      (ptsTo (sp + 0x190#64) .full rawCh104 ∗
       ptsTo copyPtr .full sm.senderRatchetKey.serialize ∗ m.Block copyPtr 33 ∗
       (ptsTo (sp + 0x1d8#64) .full ckPb32 -∗
         OptProtoChainKeyOwn m.Block (sp + 0x1d8#64) .full (some (.ofChainKey recvCk)))) ⊢
      ProtoChainOwn m.Block (sp + 0x190#64) .full newCh := by
    dsimp only [rawCh104]
    rw [ptsTo_append (by simp [leBytes64, hckPb_len]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64]),
        ptsTo_append (by simp [leBytes64])]
    simp only [List.length_append, show ∀ w : BitVec 64, (leBytes64 w).length = 8 by intro w; simp [leBytes64],
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    unfold ProtoChainOwn; dsimp only [newCh]
    rw [pure_eq_emp (hsp_off 0x190 104 (by omega)), emp_sepConj]
    have hvec0 :
        (ptsTo (sp + 0x190#64) .full (leBytes64 33#64) ∗
         ptsTo (sp + 0x198#64) .full (leBytes64 copyPtr) ∗
         ptsTo (sp + 0x1a0#64) .full (leBytes64 33#64) ∗
         ptsTo copyPtr .full sm.senderRatchetKey.serialize ∗ m.Block copyPtr 33) ⊢
        RustVecU8Own m.Block (sp + 0x190#64) .full sm.senderRatchetKey.serialize := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ 33)
      refine Entails.trans ?_ (sepExists_intro _ copyPtr)
      rw [hser_len, pure_eq_emp ⟨hsp_off 0x190 24 (by omega), Nat.le_refl 33, by decide,
            hcp_ne, hcp_bnd⟩, emp_sepConj]
      simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self,
        AtomSep.ptsToUninit_zero, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    have hvec1 :
        (ptsTo (sp + 0x1a8#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x1b0#64) .full (leBytes64 1#64) ∗
         ptsTo (sp + 0x1b8#64) .full (leBytes64 0#64)) ⊢
        RustVecU8Own m.Block (sp + 0x1a8#64) .full [] := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      rw [pure_eq_emp ⟨hsp_off 0x1a8 24 (by omega), by decide, by decide,
            by decide, by decide⟩, emp_sepConj]
      simp only [↓reduceIte, sepConj_emp, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    have hvec2 :
        (ptsTo (sp + 0x1c0#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x1c8#64) .full (leBytes64 8#64) ∗
         ptsTo (sp + 0x1d0#64) .full (leBytes64 0#64)) ⊢
        VecProtoMessageKeyOwn m.Block (sp + 0x1c0#64) .full [] := by
      unfold VecProtoMessageKeyOwn; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 8#64)
      rw [pure_eq_emp ⟨hsp_off 0x1c0 24 (by omega), by decide, by decide, by decide,
            by decide, by decide, by decide⟩, emp_sepConj]
      simp only [↓reduceIte, sepConj_emp, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    rw [show sp + 0x190#64 + 24#64 = sp + 0x1a8#64 by bv_omega,
        show sp + 0x190#64 + 48#64 = sp + 0x1c0#64 by bv_omega,
        show sp + 0x190#64 + 72#64 = sp + 0x1d8#64 by bv_omega]
    refine Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono hvec0 (AtomSep.sepConj_mono hvec1
        (AtomSep.sepConj_mono hvec2
          (sepImp_mp (ptsTo (sp + 0x1d8#64) .full ckPb32)
            (OptProtoChainKeyOwn m.Block (sp + 0x1d8#64) .full (some (.ofChainKey recvCk)))))))
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_ch190))) ?_
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_newCh)) ?_
  -- Call 16: drop_glue<Chain>(sp + 0x190)
  have hdrop_call := drop_glue_chain_rd_ok m (sp + 0x190#64) newCh pa3 sa3
    hpl.hrm (b21_ctx_rd hctx) sext.runtimeCtx hm
  rw [← hpl.drop_chain_eq] at hdrop_call
  sym_call (liftB21AtomOk b21Win0ad8Atom 0xad8 hdrop_call)
  -- Open `VecProtoChainOwn` for `ldr x8, [sp, #0x48]` and unpack `PrivateKeyAt (sp + 0x480)`!
  unfold VecProtoChainOwn; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨cD, bD, hbD, hleD, hltD, hmD, halD, hneD, hbnD⟩
  rw [hold_len] at hleD ⊢
  dsimp only [PrivateKeyAt]
  sym_open_inv as ⟨_⟩
  -- Merge `[sp+0x50..0xb4)` + `[sp+0xb4..0xb8)` (`oldSc.chainKey.index` now dead!) -> `ptsToUninit (sp+0x50) 104`!
  refine reaches_forget_ptsTo (sp + 0xb4#64) (leBytes32 oldSc.chainKey.index) 4
    (by simp [leBytes32]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 0x64 4 (by decide)
    (by rw [show (sp + 0x50#64) + 0x64#64 = sp + 0xb4#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  have hpub_raw_len : (x25519Pubkey clamped.toList).length = 32 := hs_x25519Pubkey_len clamped.toList
  have hsck32_len :
      (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 ++
        ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 0).take 16).length = 32 := by
    simp [keyToBytes32, leBytes32]
  have hrck32_len :
      (((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 ++
        ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 0).take 16).length = 32 := by
    simp [keyToBytes32, leBytes32]
  sym_steps
  -- Exit Window 10 at `+0x3d4` (`b +0x3d4`)!
  refine reaches_exit_b21Sub b21Win0ad8Atom 0xad8 0x3d4#64 ?_
    (htarget := by
      simp [shiftAtomPl, LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomAddr]; bv_omega)
  -- Re-pack `VecProtoChainOwn` and pack `OptSenderChainAt (sp+0x50)` and `RatchetStateOwn (sp+0x38) rsPopped`!!
  have hrck36_raw_len : (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).length = 36 := hrck36_len
  have hsck36_raw_len : (keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).length = 36 := hsck36_len
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := x25519Pubkey clamped.toList) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := x25519Pubkey clamped.toList) (off := 16) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := clamped.toList) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := clamped.toList) (off := 16) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 ++
          ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 0).take 16) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 ++
          ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 0).take 16) (off := 16) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 ++
          ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 0).take 16) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 ++
          ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 0).take 16) (off := 16) (by omega),
      b21_word_of_readSlice_32_n hsck36_raw_len (off := 16) (by omega)]
  simp only [show BitVec.truncate 32 1#64 = 1#32 from rfl, BitVec.add_assoc, BitVec.reduceAdd,
    List.drop_zero,
    show (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 ++
        (keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).take 16).take 16 =
        ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 by
      rw [List.take_append_of_le_length (by simp [hsck36_raw_len]), List.take_take, Nat.min_self],
    show ((((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16 ++
        (keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).take 16).drop 16).take 16 =
        (keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).take 16 by
      rw [List.drop_append_of_le_length (by simp [hsck36_raw_len])]; simp [hsck36_raw_len],
    show (((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 ++
        (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).take 16).take 16 =
        ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 by
      rw [List.take_append_of_le_length (by simp [hrck36_raw_len]), List.take_take, Nat.min_self],
    show ((((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16 ++
        (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).take 16).drop 16).take 16 =
        (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).take 16 by
      rw [List.drop_append_of_le_length (by simp [hrck36_raw_len])]; simp [hrck36_raw_len]]
  have hpack_osc :
      (ptsToU32 (sp + 0x50#64) .full 1#32 ∗
       ptsTo (sp + 0x54#64) .full ((x25519Pubkey clamped.toList).take 16) ∗
       ptsTo (sp + 0x64#64) .full (((x25519Pubkey clamped.toList).drop 16).take 16) ∗
       ptsTo (sp + 0x74#64) .full (clamped.toList.take 16) ∗
       ptsTo (sp + 0x84#64) .full ((clamped.toList.drop 16).take 16) ∗
       ptsTo (sp + 0x94#64) .full ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).take 16) ∗
       ptsTo (sp + 0xa4#64) .full (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 16).take 4) ∗
       ptsTo (sp + 0xa8#64) .full (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16)) ⊢
      OptSenderChainAt (sp + 0x50#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) := by
    have hpub_j :
        (ptsTo (sp + 0x54#64) .full ((x25519Pubkey clamped.toList).take 16) ∗
         ptsTo (sp + 0x64#64) .full (((x25519Pubkey clamped.toList).drop 16).take 16)) ⊢
        PublicKeyAt (sp + 0x54#64) .full newPub := by
      rw [b21_ptsTo_join (by simp [hpub_raw_len]; try bv_omega) (by simp [hpub_raw_len])]
      simp only [List.take_of_length_le (show ((x25519Pubkey clamped.toList).drop 16).length ≤ 16 by simp [hpub_raw_len]),
        List.take_append_drop]
      dsimp only [PublicKeyAt, newPub]; rw [pure_eq_emp (hsp_off 0x54 32 (by omega)), emp_sepConj]; exact Entails.rfl
    have hpriv_j :
        (ptsTo (sp + 0x74#64) .full (clamped.toList.take 16) ∗
         ptsTo (sp + 0x84#64) .full ((clamped.toList.drop 16).take 16)) ⊢
        PrivateKeyAt (sp + 0x74#64) .full newPriv := by
      rw [b21_ptsTo_join (by simp [hcl_len]; try bv_omega) (by simp [hcl_len])]
      simp only [List.take_of_length_le (show (clamped.toList.drop 16).length ≤ 16 by simp [hcl_len]),
        List.take_append_drop]
      dsimp only [PrivateKeyAt, newPriv]; rw [pure_eq_emp (hsp_off 0x74 32 (by omega)), emp_sepConj]; exact Entails.rfl
    have hck_j :
        (ptsTo (sp + 0x94#64) .full ((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).take 16) ∗
         ptsTo (sp + 0xa4#64) .full (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 16).take 4) ∗
         ptsTo (sp + 0xa8#64) .full (((keyToBytes32 sendCk.key ++ leBytes32 sendCk.index).drop 20).take 16)) ⊢
        ChainKeyAt (sp + 0x94#64) .full sendCk := by
      rw [← sepConj_assoc,
          b21_ptsTo_join (by simp [hsck36_raw_len]; try bv_omega) (by simp [hsck36_raw_len]),
          b21_ptsTo_join (by simp [hsck36_raw_len]; try bv_omega) (by simp [hsck36_raw_len]),
          b21_reassemble_36_ck _ hsck36_raw_len]
      exact b21_split_ck36 (sp + 0x94#64) sendCk (hsp_off 0x94 36 (by omega))
    dsimp only [OptSenderChainAt, KeyPairAt]
    rw [pure_eq_emp (hsp_off 0x50 104 (by omega)), emp_sepConj,
        show sp + 0x50#64 + 4#64 = sp + 0x54#64 by bv_omega,
        show sp + 0x54#64 + 32#64 = sp + 0x74#64 by bv_omega,
        show sp + 0x50#64 + 0x44#64 = sp + 0x94#64 by bv_omega,
        pure_eq_emp (hsp_off 0x54 64 (by omega)), emp_sepConj]
    refine Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono (AtomSep.sepConj_mono hpub_j hpriv_j) hck_j))
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_osc)) ?_
  have hpack_rs :
      (ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 cD) ∗
       ptsToU64 (sp + 0x40#64) .full bD ∗
       ptsToU64 (sp + 0x48#64) .full 5#64 ∗
       (if cD = 0 then emp else
         ProtoChainSliceOwn m.Block bD .full oldChs ∗
         ptsToUninit (bD + BitVec.ofNat 64 (104 * 5)) (104 * (cD - 5)) ∗ m.Block bD (104 * cD)) ∗
       OptSenderChainAt (sp + 0x50#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) ∗
       ptsTo (sp + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
       ptsToU64 (sp + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
       ptsToU32 (sp + 0xe0#64) .full (if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32) ∗
       ptsTo (sp + 0xe4#64) .full padRs4) ⊢
      RatchetStateOwn m.Block (sp + 0x38#64) .full rsPopped := by
    have hvec_rs :
        (ptsToU64 (sp + 0x38#64) .full (BitVec.ofNat 64 cD) ∗
         ptsToU64 (sp + 0x40#64) .full bD ∗
         ptsToU64 (sp + 0x48#64) .full 5#64 ∗
         (if cD = 0 then emp else
           ProtoChainSliceOwn m.Block bD .full oldChs ∗
           ptsToUninit (bD + BitVec.ofNat 64 (104 * 5)) (104 * (cD - 5)) ∗ m.Block bD (104 * cD))) ⊢
        VecProtoChainOwn m.Block (sp + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) := by
      unfold VecProtoChainOwn; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ cD)
      refine Entails.trans ?_ (sepExists_intro _ bD)
      rw [show (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length = 5 from hold_len,
          pure_eq_emp ⟨hbD, hleD, hltD, hmD, halD, hneD, hbnD⟩, emp_sepConj]
      exact Entails.rfl
    unfold RatchetStateOwn; dsimp only [rsPopped, prevCtr]
    refine Entails.trans ?_ (sepExists_intro _ padRs4)
    rw [pure_eq_emp ⟨hsp_off 0x38 176 (by omega), hpadRs4⟩, emp_sepConj,
        show sp + 0x38#64 + 0x18#64 = sp + 0x50#64 by bv_omega,
        show sp + 0x38#64 + 0x80#64 = sp + 0xb8#64 by bv_omega,
        show sp + 0x38#64 + 0xa0#64 = sp + 0xd8#64 by bv_omega,
        show sp + 0x38#64 + 0xa8#64 = sp + 0xe0#64 by bv_omega,
        show sp + 0x38#64 + 0xac#64 = sp + 0xe4#64 by bv_omega]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ hvec_rs)
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_rs)) ?_
  -- Reclaim `ChainKeyAt (sp + 0x3c0#64)` -> `ptsToUninit (sp + 0x3c0) 36` (for `Formatter` 24 B at `sp + 0x3c0`!)
  dsimp only [ChainKeyAt, ptsToU32]
  sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (sp + 0x3c0#64) (keyToBytes32 recvCk.key) 32 (by simp [keyToBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x3e0#64) (leBytes32 recvCk.index) 4 (by simp [leBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x3c0#64) 32 4 (by decide)
    (by rw [show (sp + 0x3c0#64) + 32#64 = sp + 0x3e0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  -- Window 11: b21Win03d4Atom (+0x3d4..+0x450)
  refine reaches_with_b21Sub b21Win03d4Atom 0x3d4 0x0 hpl hctx b21Win03d4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode11 hven11 => ?_
  have _ := hcode11
  have _ := hven11 b21Win03d4Atom.id 0x48
  have _ := hven11 b21Win03d4Atom.id 0x78
  have hrck_t16 : ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).take 16).length = 16 := by
    simp [hrck36_raw_len]
  have hrck_d20 : (((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16).length = 16 := by
    simp [hrck36_raw_len]
  sym_steps to 0x48
  simp only [
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
    show sp + 1360#64 - 64#64 = sp + 1296#64 by bv_omega,
    show BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) &&& 18446744069414649855#64 |||
        1610612736#64)) = 0x60000020#64 from rfl,
    shiftAtomPl_atomAddr_ne pl bug21TryDecryptAtom.id b21Win03d4Atom.id bug21FmtWriteVtAtomId 980,
    BitVec.add_assoc, BitVec.reduceAdd]
  -- Prepare exact `ptsToU64` slots for `protocolAddressFmtSpec` (`fmtPtr = sp+0x3c0`, `strPtr = sp+0x510`)!
  have hprep_fmt :
      (ptsTo (sp + 0x510#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
       ptsTo (sp + 0x520#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x3c0#64) .full (leBytes64 (sp + 0x510#64)) ∗
       ptsTo (sp + 0x3c8#64) .full (leBytes64 (pl.atomAddr bug21FmtWriteVtAtomId)) ∗
       ptsTo (sp + 0x3d0#64) .full (leBytes64 0x60000020#64)) =
      (ptsToU64 (sp + 0x510#64) .full 0#64 ∗
       ptsToU64 (sp + 0x518#64) .full 1#64 ∗
       ptsToU64 (sp + 0x520#64) .full 0#64 ∗
       ptsToU64 (sp + 0x3c0#64) .full (sp + 0x510#64) ∗
       ptsToU64 (sp + 0x3c8#64) .full (pl.atomAddr bug21FmtWriteVtAtomId) ∗
       ptsToU64 (sp + 0x3d0#64) .full 0x60000020#64) := by
    rw [ptsTo_append (by simp [leBytes64])]
    dsimp only [ptsToU64]
    simp only [show (leBytes64 0#64).length = 8 by simp [leBytes64],
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hprep_fmt))) ?_
  -- Call 17: ProtocolAddress::fmt(senderPtr, fmtPtr = sp+0x3c0, strPtr = sp+0x510, vtPtr = bug21FmtWriteVtAtomId)
  have _ : pl.atomAddr bug21FmtWriteVtAtomId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug21FmtWriteVtAtomId = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id :=
    Or.inl hpl.fmt_write_vt_eq
  sym_call (liftB21SymOk b21Win03d4Atom 0x3d4
    (sext.protocol_addr_fmt_ok senderPtr (sp + 0x3c0#64) (sp + 0x510#64)
      (pl.atomAddr bug21FmtWriteVtAtomId) dqS senderName senderDev32 pa3 sa3))
  sym_open_inv as ⟨pa4, sa4, fmtBytes, hfmt_ret, hpa4, hsa4⟩
  -- Open `RustVecU8Own m.Block (sp + 0x510#64) .full fmtBytes` and join 16 B at `sp + 0x510` for `ldp x28, x27`!
  unfold RustVecU8Own; simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨fCap, fBuf, _, hfLenLe, hfCapLt, hfNe, hfBnd⟩
  have hjoin_fstr :
      (ptsToU64 (sp + 0x510#64) .full (BitVec.ofNat 64 fCap) ∗
       ptsToU64 (sp + 0x518#64) .full fBuf) =
      ptsTo (sp + 0x510#64) .full (leBytes64 (BitVec.ofNat 64 fCap) ++ leBytes64 fBuf) := by
    dsimp only [ptsToU64]; rw [b21_ptsTo_join (by simp [leBytes64]; try bv_omega) (by simp [leBytes64])]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_fstr))) ?_
  sym_branch hcbnz
  · exact False.elim (by simp [hfmt_ret] at hcbnz)
  sym_steps to 0x78
  -- Pack `ChainKeyAt (sp + 0x2d0#64) .full recvCk`!
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 msgTypeW32)) =
        BitVec.zeroExtend 64 msgTypeW32 by
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
          BitVec.zero_or]; bv_omega,
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 20).take 16)
        (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE
        (xs := (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).take 16)
        (off := 0) (by omega),
      hg_x27, b21_word_of_readSlice_32_n hrck36_raw_len (off := 16) (by omega)]
  simp only [List.drop_zero, List.take_take, Nat.min_self]
  have hpack_rck2d0 :
      (ptsTo (sp + 0x2d0#64) .full (rck36.take 16) ∗
       ptsTo (sp + 0x2e0#64) .full ((rck36.drop 16).take 4) ∗
       ptsTo (sp + 0x2e4#64) .full ((rck36.drop 20).take 16)) ⊢
      ChainKeyAt (sp + 0x2d0#64) .full recvCk := by
    rw [← sepConj_assoc,
        b21_ptsTo_join (by simp [hrck36_len]; try bv_omega) (by simp [hrck36_len]),
        b21_ptsTo_join (by simp [hrck36_len]; try bv_omega) (by simp [hrck36_len]),
        b21_reassemble_36_ck rck36 hrck36_len]
    exact b21_split_ck36 (sp + 0x2d0#64) recvCk (hsp_off 0x2d0 36 (by omega))
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_rck2d0)) ?_
  -- Split `ptsToUninit (sp + 0x190#64) 104` into `[0x58, 16]` for `consume_message_key` sret!
  have hseg_cmk := ptsToUninit_eq_segments (base := sp + 0x190#64) [0x58, 16] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg_cmk
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg_cmk
  rw [hseg_cmk]
  -- Provide `ptsTo fBuf .full fmtBytes` and `fBuf.toNat + fmtBytes.length ≤ 2 ^ 64` for both `fCap = 0` and `fCap ≠ 0`!
  have hfmt_pts : (if fCap = 0 then emp else
      ptsTo fBuf .full fmtBytes ∗ ptsToUninit (fBuf + BitVec.ofNat 64 fmtBytes.length) (fCap - fmtBytes.length) ∗
      m.Block fBuf fCap) ⊢
      ⌜fBuf.toNat + fmtBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo fBuf .full fmtBytes ∗
      (if fCap = 0 then emp else
        ptsToUninit (fBuf + BitVec.ofNat 64 fmtBytes.length) (fCap - fmtBytes.length) ∗ m.Block fBuf fCap) := by
    by_cases hc0 : fCap = 0
    · subst hc0; have hfl0 : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hfl0; simp only [↓reduceIte, List.length_nil, Nat.add_zero, ptsTo_nil]
      rw [pure_eq_emp (Nat.le_of_lt fBuf.isLt), emp_sepConj, emp_sepConj]; exact Entails.rfl
    · simp only [hc0, ↓reduceIte]
      rw [pure_eq_emp (by omega : fBuf.toNat + fmtBytes.length ≤ 2 ^ 64), emp_sepConj]; sep_perm
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hfmt_pts)) ?_
  sym_open_inv as ⟨hfb_bnd⟩
  have habort_if : abortPre =
      (if (pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rsPopped).1 =
        .error .panic then abortPre else emp) := by
    rw [hcmkPanic]; simp
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq habort_if))) ?_
  have _ : fmtBytes.length < 2 ^ 63 := by omega
  have _ : pops.consumeMkPhys ≤ pa4 := by omega
  have _ : pops.consumeMkSlots ≤ sa4 := by omega
  have _ : (BitVec.zeroExtend 64 msgTypeW32).truncate 8 = messageTypeByte msgType := by
    rw [← hmt8]; bv_omega
  -- Call 18: RatchetState::consume_message_key → SIGABRT (`post = ⌜False⌝`)!!
  sym_call (liftB21SymOk b21Win03d4Atom 0x3d4
    (pext.ratchet_consume_mk_ok hallowCmk (sp + 0x190#64) (sp + 0x38#64) (smPtr + 0x38#64)
      (sp + 0x2d0#64) fBuf dqSm .full .full rsPopped sm.senderRatchetKey recvCk sm.counter
      msgType fmtBytes pa4 sa4))
  -- Goal now has `(if (pops.consumeMkEval ...).1 = .error .panic then ⌜False⌝ else ...)` in the precondition!
  rw [hcmkPanic]; simp only [↓reduceIte]
  exact reaches_contradict_false (by sep_frame)

set_option maxHeartbeats 1600000 in
/-- Stage 2 of `Natural/Bug21`'s mutated `try_decrypt_with_state<ratchet::Coins>`:
from `+0x6f8` (with `CreateChainResultOwn` from `create_chain #1`), derives the new sender
ratchet keypair, runs `create_chain #2`, serializes `theirEk`, grows `receiverChains` if `cap = 5`,
and hands off at `+0xa68` to `bug21_td_stage2b_ok`. -/
theorem bug21_td_stage2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : Bug21TryDecryptPlacement pl) (hctx : ctx ⊢ Bug21TryDecryptCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sext : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (senderPtr smPtr nextPtr sp : BitVec 64)
    (dqS dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName tape : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (padRs4 : List (BitVec 8))
    (pa1 sa1 capRem : Nat) (rb1 : MachineRegs)
    (hrb_sp : rb1.sp = sp) (hrb_x29 : rb1.x29 = sp + 0x550#64)
    (hrb_x22 : rb1.x22 = smPtr) (hrb_x23 : rb1.x23 = sp + 0x2c0#64)
    (hrb_x24 : rb1.x24.truncate 8 = messageTypeByte msgType)
    (hrb_x25 : rb1.x25 = sp + 0x190#64) (hrb_x26 : rb1.x26 = sp + 0x3c0#64)
    (hrb_x28 : rb1.x28 = sp + 0x38#64)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x5b0 ≤ 2 ^ 64)
    (hcap_rem : Nat.max 1184 (Nat.max (48 + m.mallocStackNeed) (Nat.max (48 + m.freeStackNeed) pops.callStack)) ≤ capRem)
    (hdom : Bug21TryDecryptDom F pops sd sm msgType senderName recipientName tape)
    (htr_ok : pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr)
    (hrc5 : tr.ratchet.receiverChains.length = 5)
    (hsc_some : tr.ratchet.senderChain = some oldSc)
    (hcc1_ok : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk))
    (hrk1_len : rk1Bs.length = 32) (hpadRs4 : padRs4.length = 4)
    (hpa1 : 3 * pops.callPhys + pops.consumeMkPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : 3 * pops.callSlots + pops.consumeMkSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    Reaches onExit (pl.atomAddr bug21TryDecryptAtom.id + 0x6f8#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp capRem ∗
        ptsToUninit sp 0x28 ∗
        ptsToU32 (sp + 0x28#64) .full sm.counter ∗
        ptsToUninit (sp + 0x2c#64) 4 ∗
        ptsToU64 (sp + 0x30#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (sp + 0x38#64) .full
          (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (sp + 0x50#64) 0x64 ∗
        ptsToU32 (sp + 0xb4#64) .full oldSc.chainKey.index ∗
        ptsToUninit (sp + 0xb8#64) 32 ∗
        ptsToU64 (sp + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToUninit (sp + 0xe0#64) 4 ∗
        ptsTo (sp + 0xe4#64) .full padRs4 ∗
        CreateChainResultOwn m.Block (sp + 0x190#64) .full (.ok (rk1Bs, recvCk)) ∗
        ptsToUninit (sp + 0x1d8#64) 0x378 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa1 sa1 ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  rcases hdom with ⟨_, _, _, hsn_len, htape32, _, _, _, tr', htr'_ok, _, _, oldSc', hsc'_some,
    rk1Bs', recvCk', hcc1'_ok, hstage2_dom⟩
  have htr_eq : tr = tr' := Except.ok.inj (htr_ok.symm.trans htr'_ok)
  rcases htr_eq with rfl
  have hsc_eq : oldSc = oldSc' := Option.some.inj (hsc_some.symm.trans hsc'_some)
  rcases hsc_eq with rfl
  have hcc1_eq : (rk1Bs, recvCk) = (rk1Bs', recvCk') := Except.ok.inj (hcc1_ok.symm.trans hcc1'_ok)
  rcases Prod.mk.inj hcc1_eq with ⟨rfl, rfl⟩
  have hraw32 : (tape.take 32).length = 32 := by rw [List.length_take]; omega
  obtain ⟨rk2Bs, sendCk, hcc2_ok, hchOk, hmf_le, hallowCmk, hcmkDom, hcmkPanic⟩ := hstage2_dom hraw32
  let clamped := clampScalar ⟨tape.take 32, hraw32⟩
  let newPriv : PrivateKey := ⟨clamped⟩
  let newPub : PublicKey := ⟨⟨x25519Pubkey clamped.toList, hs_x25519Pubkey_len clamped.toList⟩⟩
  let prevCtr : BitVec 32 := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
  let rsPopped : RatchetState :=
    { tr.ratchet with
      rootKey := bytesToKey32 rk2Bs
      senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
      previousCounter := prevCtr }
  have hsp_off : ∀ (off len : Nat), 0 < len ∧ off + len ≤ 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len ⟨hpos, hle⟩
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hsp_al8 : ∀ (off : Nat), off % 8 = 0 → off < 0x5b0 →
      (sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hle
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt]; omega
  have hsp_ne0 : ∀ (off : Nat), 0 < off ∧ off < 0x5b0 → sp + BitVec.ofNat 64 off ≠ 0#64 := by
    intro off ⟨hpos, hle⟩ hz
    have hoff_lt : off < 2 ^ 64 := by omega
    have hsum_lt : sp.toNat + off < 2 ^ 64 := by omega
    have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hsum_lt] at h1
    simp at h1; omega
  have hrb1 : rb1 = { rb1 with
      sp := sp, x29 := sp + 0x550#64, x22 := smPtr, x23 := sp + 0x2c0#64,
      x25 := sp + 0x190#64, x26 := sp + 0x3c0#64, x28 := sp + 0x38#64 } := by
    cases rb1; dsimp only at *; subst hrb_sp hrb_x29 hrb_x22 hrb_x23 hrb_x25 hrb_x26 hrb_x28; rfl
  rw [hrb1]
  -- Window 6: b21Win06f8Atom (+0x6f8..+0x7c4)
  refine reaches_with_b21Sub b21Win06f8Atom 0x6f8 0x0 hpl hctx b21Win06f8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode6 hven6 => ?_
  have _ := hcode6
  have _ := hven6 b21Win06f8Atom.id 0x64
  have _ := hven6 b21Win06f8Atom.id 0x98
  have _ := hven6 b21Win06f8Atom.id 0xa8
  have _ := hven6 b21Win06f8Atom.id 0xbc
  -- Open `CreateChainResultOwn` and join `rck36 = keyToBytes32 recvCk.key ++ leBytes32 recvCk.index`
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  sym_open_inv as ⟨_, _, _⟩
  let rck36 : List (BitVec 8) := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
  have hrck36_len : rck36.length = 36 := by simp [rck36, keyToBytes32, leBytes32]
  have hjoin_rck36 :
      (ptsTo (sp + 0x190#64 + 0x24#64) .full (keyToBytes32 recvCk.key) ∗
       ptsTo (sp + 0x190#64 + 0x24#64 + 0x20#64) .full (leBytes32 recvCk.index)) =
      ptsTo (sp + 0x1b4#64) .full rck36 := by
    dsimp only [rck36]
    rw [show sp + 0x190#64 + 0x24#64 = sp + 0x1b4#64 by bv_omega,
        show sp + 0x1b4#64 + 0x20#64 = sp + 0x1d4#64 by bv_omega,
        b21_ptsTo_join (by simp [keyToBytes32]; try bv_omega) (by simp [keyToBytes32, leBytes32])]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_rck36))) ?_
  rw [show sp + 0x190#64 + 4#64 = sp + 0x194#64 by bv_omega]
  -- Split [sp+0x1d8..0x550) (0x378 = 888 B) into clean sub-segments for Window 6!
  have hseg6 := ptsToUninit_eq_segments (base := sp + 0x1d8#64)
    [0x1e8, 36, 0x7c, 32, 32, 16, 32, 32, 32, 32, 0x20] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg6
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg6
  rw [hseg6]
  sym_steps to 0x60
  -- Reclaim [sp+0x190..0x1d8) (72 B) so `stp q0, q0, [x25]` writes 32 zero bytes cleanly!
  refine reaches_forget_ptsTo (sp + 0x190#64) (leBytes32 0#32) 4 (by simp [leBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x194#64) rk1Bs 32 hrk1_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1b4#64) rck36 36 hrck36_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 4 32 (by decide)
    (by rw [show (sp + 0x190#64) + 4#64 = sp + 0x194#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 36 36 (by decide)
    (by rw [show (sp + 0x190#64) + 36#64 = sp + 0x1b4#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x64
  -- Reclaim the 32 zero bytes at [sp+0x190..0x1b0) back to `ptsToUninit (sp + 0x190#64) 32` for `coins_fill`
  refine reaches_forget_ptsTo (sp + 0x190#64) (leBytes128 0#128 ++ leBytes128 0#128) 32
    (by simp [leBytes128]) (by sep_frame; exact Entails.rfl) ?_
  -- Call 7: signal_session_coins_fill(sp + 0x190, 32)
  have _ := hsp_off 0x190 32 (by omega)
  have _ := hsp_off 0x190 72 (by omega)
  have _ := hsp_off 0x460 32 (by omega)
  have _ := hsp_off 0x510 32 (by omega)
  have _ := hsp_off 0x4b0 32 (by omega)
  have _ := hsp_ne0 0x4b0 (by omega)
  have _ := hsp_al8 0x190 (by decide) (by omega)
  have _ := hsp_off 0x38 16 (by omega)
  have _ := hsp_al8 0x38 (by decide) (by omega)
  have _ := hsp_off 0x3c0 24 (by omega)
  have _ := hsp_al8 0x3c0 (by decide) (by omega)
  have _ := hsp_off 0x510 24 (by omega)
  have _ := hsp_al8 0x510 (by decide) (by omega)
  have _ := hsp_off 0x190 0x58 (by omega)
  sym_call (liftB21SymOk b21Win06f8Atom 0x6f8
    (coins_fill_uninit_sym_ok dqTape (sp + 0x190#64) nextPtr 32 tape hpl.hrm.coins
      (rd_ctx_coins_code (b21_ctx_rd hctx))))
  have ⟨hdraw_eq, hmin32⟩ := b21_coinsDraw_32 htape32
  rw [hdraw_eq, hmin32]
  -- Reclaim dead [sp+0x510..0x520) (rck[0..16]) + [sp+0x520..0x530) -> 32 B uninit, and [sp+0x460..0x470) + [sp+0x470..0x480) -> 32 B uninit!
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x510#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  refine reaches_merge_uninit (sp + 0x510#64) 16 16 (by decide)
    (by rw [show (sp + 0x510#64) + 16#64 = sp + 0x520#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x460#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  refine reaches_merge_uninit (sp + 0x460#64) 16 16 (by decide)
    (by rw [show (sp + 0x460#64) + 16#64 = sp + 0x470#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  -- Split `tape.take 32` into 1 + 30 + 1 for scalar clamping at `+0x77c` / `+0x784`!
  rw [b21_ptsTo_split_1_30_1 (sp + 0x190#64) (tape.take 32) hraw32]
  sym_steps to 0x90
  rw [b21_and32_0xf8_clamp, b21_bfm32_0_5_clamp]
  have hcl_merge := b21_clampScalar_merge_1_30_1 (sp + 0x190#64) (tape.take 32) hraw32
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hcl_merge))) ?_
  have hcl_len : clamped.toList.length = 32 := clamped.toList_length
  sym_steps to 0x98
  -- Reassemble `clamped.toList` at `sp + 0x510` for `derive_public_key_bytes`!
  rw [b21_ldp_stp_q_32 hcl_len]
  -- Call 8: PrivateKey::derive_public_key_bytes(sp + 0x510, sret = sp + 0x460)
  sym_call (liftB21SymOk b21Win06f8Atom 0x6f8
    (pext.private_key_derive_pub_ok (sp + 0x460#64) (sp + 0x510#64) .full clamped.toList))
  sym_steps to 0xa8
  -- Pack `PrivateKeyAt (sp + 0x480#64) .full newPriv`
  rw [b21_ldp_stp_q_32_direct hcl_len]
  have hpack_cl480 :
      ptsTo (sp + 0x480#64) .full clamped.toList ⊢
      PrivateKeyAt (sp + 0x480#64) .full newPriv := by
    dsimp only [PrivateKeyAt, newPriv]
    rw [pure_eq_emp (hsp_off 0x480 32 (by omega)), emp_sepConj]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hpack_cl480)) ?_
  -- Call 9: x25519_dalek::StaticSecret::drop(sp + 0x510)
  sym_call (liftB21SymOk b21Win06f8Atom 0x6f8
    (pext.x25519_static_drop_ok (sp + 0x510#64) clamped.toList))
  -- Reclaim [sp+0x190..0x1b0) (clamped) + [sp+0x1b0..0x1d8) (40 B) -> `ptsToUninit (sp+0x190) 72`
  refine LibsignalBinary.Proofs.Cli.RatchetDrop1.reaches_forget_ptsTo (sp + 0x190#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [List.Vector.toList_length]) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 32 40 (by decide)
    (by rw [show (sp + 0x190#64) + 32#64 = sp + 0x1b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  -- Pack `ptsTo (sp + 0x4b0#64) .full rk1Bs` for `create_chain #2`!
  rw [b21_word_of_readSlice_32 hrk1_len 0 (by omega),
      b21_word_of_readSlice_64 hrk1_len (off := 4) (by omega),
      b21_word_of_readSlice_128 hrk1_len (off := 12) (by omega),
      b21_word_of_readSlice_32 hrk1_len 28 (by omega)]
  have hjoin_rk1 :
      (ptsTo (sp + 0x4b0#64) .full ((rk1Bs.drop 0).take 4) ∗
       ptsTo (sp + 0x4b4#64) .full ((rk1Bs.drop 4).take 8) ∗
       ptsTo (sp + 0x4bc#64) .full ((rk1Bs.drop 12).take 16) ∗
       ptsTo (sp + 0x4cc#64) .full ((rk1Bs.drop 28).take 4)) ⊢
      ptsTo (sp + 0x4b0#64) .full rk1Bs := by
    simp only [List.drop_zero]
    have h1 := b21_ptsTo_join (p := sp + 0x4b0#64) (q := sp + 0x4b4#64) (dq := .full)
      (a := rk1Bs.take 4) (b := (rk1Bs.drop 4).take 8) (by simp [hrk1_len]; try bv_omega) (by simp [hrk1_len])
    have h2 := b21_ptsTo_join (p := sp + 0x4b0#64) (q := sp + 0x4bc#64) (dq := .full)
      (a := rk1Bs.take 4 ++ (rk1Bs.drop 4).take 8) (b := (rk1Bs.drop 12).take 16)
      (by simp [hrk1_len]; try bv_omega) (by simp [hrk1_len])
    have h3 := b21_ptsTo_join (p := sp + 0x4b0#64) (q := sp + 0x4cc#64) (dq := .full)
      (a := rk1Bs.take 4 ++ (rk1Bs.drop 4).take 8 ++ (rk1Bs.drop 12).take 16) (b := (rk1Bs.drop 28).take 4)
      (by simp [hrk1_len]; try bv_omega) (by simp [hrk1_len])
    refine Entails.trans (by sep_perm) ?_
    rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, h3, b21_reassemble_32_rk rk1Bs hrk1_len]
    exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hjoin_rk1)) ?_
  sym_steps to 0xbc
  -- Call 10: RootKey::create_chain #2 (rk1Bs @ sp+0x4b0, theirEk @ smPtr+0x38, newPriv @ sp+0x480)
  sym_call (liftB21SymOk b21Win06f8Atom 0x6f8
    (pext.root_key_create_chain_ok (sp + 0x190#64) (sp + 0x4b0#64) (smPtr + 0x38#64)
      (sp + 0x480#64) .full dqSm .full rk1Bs sm.senderRatchetKey newPriv pa1 sa1))
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  rw [hcc2_ok]; dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  sym_open_inv as ⟨_, hrk2_len, _⟩
  sym_steps
  -- Exit Window 6 at +0x880 (`b.ne` taken since tag 0 ≠ 1)
  refine reaches_exit_b21Sub b21Win06f8Atom 0x6f8 0x880#64 ?_
  -- Window 7: b21Win0880Atom (+0x880..+0x8d4)
  refine reaches_with_b21Sub b21Win0880Atom 0x880 0x0 hpl hctx b21Win0880Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode7 hven7 => ?_
  have _ := hcode7
  have _ := hven7 b21Win0880Atom.id 0x48
  -- Join `sck36 = keyToBytes32 sendCk.key ++ leBytes32 sendCk.index` at `sp + 0x1b4`
  let sck36 : List (BitVec 8) := keyToBytes32 sendCk.key ++ leBytes32 sendCk.index
  have hsck36_len : sck36.length = 36 := by simp [sck36, keyToBytes32, leBytes32]
  have hjoin_sck36 :
      (ptsTo (sp + 0x190#64 + 0x24#64) .full (keyToBytes32 sendCk.key) ∗
       ptsTo (sp + 0x190#64 + 0x24#64 + 0x20#64) .full (leBytes32 sendCk.index)) =
      ptsTo (sp + 0x1b4#64) .full sck36 := by
    dsimp only [sck36]
    rw [show sp + 0x190#64 + 0x24#64 = sp + 0x1b4#64 by bv_omega,
        show sp + 0x1b4#64 + 0x20#64 = sp + 0x1d4#64 by bv_omega,
        b21_ptsTo_join (by simp [keyToBytes32]; try bv_omega) (by simp [keyToBytes32, leBytes32])]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_sck36))) ?_
  rw [show sp + 0x190#64 + 4#64 = sp + 0x194#64 by bv_omega]
  sym_steps to 0x48
  -- Reassemble `rk2Bs` at `sp + 0xb8` and simplify `prevCtr` at `sp + 0xe0`!
  rw [b21_prevCtr_csinc,
      b21_word_of_readSlice_32 hrk2_len 0 (by omega),
      b21_word_of_readSlice_64 hrk2_len (off := 4) (by omega),
      b21_word_of_readSlice_128 hrk2_len (off := 12) (by omega),
      b21_word_of_readSlice_32 hrk2_len 28 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hjoin_rk2 :
      (ptsTo (sp + 0xb8#64) .full ((rk2Bs.drop 0).take 4) ∗
       ptsTo (sp + 0xbc#64) .full ((rk2Bs.drop 4).take 8) ∗
       ptsTo (sp + 0xc4#64) .full ((rk2Bs.drop 12).take 16) ∗
       ptsTo (sp + 0xd4#64) .full ((rk2Bs.drop 28).take 4)) =
      ptsTo (sp + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) := by
    rw [keyToBytes32_bytesToKey32 hrk2_len]
    simp only [List.drop_zero]
    have h1 := b21_ptsTo_join (p := sp + 0xb8#64) (q := sp + 0xbc#64) (dq := .full)
      (a := rk2Bs.take 4) (b := (rk2Bs.drop 4).take 8) (by simp [hrk2_len]; try bv_omega) (by simp [hrk2_len])
    have h2 := b21_ptsTo_join (p := sp + 0xb8#64) (q := sp + 0xc4#64) (dq := .full)
      (a := rk2Bs.take 4 ++ (rk2Bs.drop 4).take 8) (b := (rk2Bs.drop 12).take 16)
      (by simp [hrk2_len]; try bv_omega) (by simp [hrk2_len])
    have h3 := b21_ptsTo_join (p := sp + 0xb8#64) (q := sp + 0xd4#64) (dq := .full)
      (a := rk2Bs.take 4 ++ (rk2Bs.drop 4).take 8 ++ (rk2Bs.drop 12).take 16) (b := (rk2Bs.drop 28).take 4)
      (by simp [hrk2_len]; try bv_omega) (by simp [hrk2_len])
    rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, h3, b21_reassemble_32_rk rk2Bs hrk2_len]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (Entails.of_eq hjoin_rk2))) ?_
  -- Call 11: PublicKey::serialize(smPtr + 0x38)
  sym_call (liftB21SymOk b21Win0880Atom 0x880
    (pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa2 sa2))
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨_, hser_ne, hser_bnd, hser_len_reg⟩
  have hser_len : sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sm.senderRatchetKey.bytes.toList_length]
  rw [hser_len] at hser_bnd hser_len_reg ⊢
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [hser_len_reg]
  sym_bind_regs rbSer
  let serPtr : BitVec 64 := rbSer.x0
  sym_steps
  -- Exit Window 7 at +0x9ac (`tbz x1, #0x3f` taken since bit 63 of 33 is 0)
  refine reaches_exit_b21Sub b21Win0880Atom 0x880 0x9ac#64 ?_
  -- Window 8: b21Win09acAtom (+0x9ac..+0x9e8)
  refine reaches_with_b21Sub b21Win09acAtom 0x9ac 0x0 hpl hctx b21Win09acAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode8 hven8 => ?_
  have _ := hcode8
  have _ := hven8 b21Win09acAtom.id 0x10
  have _ := hven8 b21Win09acAtom.id 0x20
  have _ := hven8 b21Win09acAtom.id 0x34
  sym_steps to 0x10
  -- Call 12: __rust_no_alloc_shim_is_unstable_v2
  sym_call (liftB21SymOk b21Win09acAtom 0x9ac
    (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime sext.runtimeCtx))
  sym_steps to 0x20
  -- Call 13: __rust_alloc(33, 1)
  sym_call (liftB21SymOk b21Win09acAtom 0x9ac
    (rust_alloc_in_runtime_ctx m (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)
      hpl.hrm.runtime sext.runtimeCtx hm))
  sym_open_inv as ⟨hcp_ne, _, _, hcp_bnd⟩
  sym_bind_regs rbAl
  let copyPtr : BitVec 64 := rbAl.x0
  sym_steps to 0x24
  sym_branch hcbz
  · exact False.elim (hcp_ne (beq_iff_eq.mp hcbz))
  sym_steps to 0x34
  -- Call 14: memcpy(copyPtr, serPtr, 33)
  sym_call (liftB21SymOk b21Win09acAtom 0x9ac
    (memcpy_in_rd .full sm.senderRatchetKey.serialize hpl.hrm (b21_ctx_rd hctx)))
  sym_steps
  -- Exit Window 8 at +0xa44 (`b +0xa44`)
  refine reaches_exit_b21Sub b21Win09acAtom 0x9ac 0xa44#64 ?_
  -- Reclaim [sp+0x190..0x1d8) (72 B from `create_chain #2`) -> `[32, 40]` for `ChainKey::to_pb`!
  refine reaches_forget_ptsTo (sp + 0x190#64) (leBytes32 0#32) 4 (by simp [leBytes32])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x194#64) rk2Bs 32 hrk2_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1b4#64) sck36 36 hsck36_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 4 32 (by decide)
    (by rw [show (sp + 0x190#64) + 4#64 = sp + 0x194#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x190#64) 36 36 (by decide)
    (by rw [show (sp + 0x190#64) + 36#64 = sp + 0x1b4#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  -- Pack `ChainKeyAt (sp + 0x3c0#64) .full recvCk` for `ChainKey::to_pb` and simplify 32B `rck36`/`sck36` spills!
  rw [b21_word_of_readSlice_128 hrck36_len (off := 0) (by omega),
      b21_word_of_readSlice_32_n hrck36_len (off := 16) (by omega),
      b21_word_of_readSlice_128 hrck36_len (off := 20) (by omega),
      b21_word_of_readSlice_128 hsck36_len (off := 0) (by omega),
      b21_word_of_readSlice_128 hsck36_len (off := 20) (by omega)]
  have hjoin_rck3c0 :
      (ptsTo (sp + 0x3c0#64) .full ((rck36.drop 0).take 16) ∗
       ptsTo (sp + 0x3d0#64) .full ((rck36.drop 16).take 4) ∗
       ptsTo (sp + 0x3d4#64) .full ((rck36.drop 20).take 16)) ⊢
      ChainKeyAt (sp + 0x3c0#64) .full recvCk := by
    simp only [List.drop_zero]
    have h1 := b21_ptsTo_join (p := sp + 0x3c0#64) (q := sp + 0x3d0#64) (dq := .full)
      (a := rck36.take 16) (b := (rck36.drop 16).take 4) (by simp [hrck36_len]; try bv_omega) (by simp [hrck36_len])
    have h2 := b21_ptsTo_join (p := sp + 0x3c0#64) (q := sp + 0x3d4#64) (dq := .full)
      (a := rck36.take 16 ++ (rck36.drop 16).take 4) (b := (rck36.drop 20).take 16)
      (by simp [hrck36_len]; try bv_omega) (by simp [hrck36_len])
    refine Entails.trans (by sep_perm) ?_
    rw [← sepConj_assoc, h1, h2, b21_reassemble_36_ck rck36 hrck36_len]
    exact b21_split_ck36 (sp + 0x3c0#64) recvCk (hsp_off 0x3c0 36 (by omega))
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ hjoin_rck3c0)) ?_
  -- Window 9: b21Win0a44Atom (+0xa44..+0xad8)
  refine reaches_with_b21Sub b21Win0a44Atom 0xa44 0x0 hpl hctx b21Win0a44Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hcode9 hven9 => ?_
  have _ := hcode9
  have _ := hven9 b21Win0a44Atom.id 0x8
  have _ := hven9 b21Win0a44Atom.id 0x20
  have _ := hven9 b21Win0a44Atom.id 0x74
  have hseg_pb := ptsToUninit_eq_segments (base := sp + 0x190#64) [32, 40] (by decide)
  dsimp only [UninitSegments, listNatSum] at hseg_pb
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg_pb
  rw [hseg_pb]
  sym_steps to 0x8
  -- Call 15: ChainKey::to_pb(sp + 0x3c0, sret = sp + 0x190)
  sym_call (liftB21SymOk b21Win0a44Atom 0xa44
    (pext.chain_key_to_pb_ok (sp + 0x190#64) (sp + 0x3c0#64) .full recvCk
      (pa2 - mallocPhysCost 33 - mallocPhysCost 33)
      (sa2 - mallocSlotsCost 33 - mallocSlotsCost 33)))
  -- Expose `OptProtoChainKeyOwn` at `sp + 0x190` as 32 raw bytes `ckPb32` + relocation wand to `sp + 0x1d8`!
  -- Wait: we write `ckPb32` to `rcBuf' + 520 + 0x48` and then copy it right back to `sp + 0x190 + 0x48`!
  -- So relocate directly to `sp + 0x1d8` (`(sp + 0x190) + 0x48`)!!
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
    (sepConj_mono_left _ (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk))
      (sp + 0x190#64) (sp + 0x1d8#64) (hsp_off 0x1d8 32 (by omega))))) ?_
  sym_open_inv as ⟨ckPb32, hckPb_len⟩
  -- Open `VecProtoChainOwn` at `sp + 0x38` (length = 5!)
  let oldChs : List ProtoChainData := tr.ratchet.receiverChains.map .ofReceiverChain
  have hold_len : oldChs.length = 5 := by simp [oldChs, hrc5]
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcCap, rcBuf, _, hrc_ge5, hrc_lt, hrc_mul, hrc_ne0, hrc_al, hrc_bnd⟩
  rw [hold_len] at hrc_ge5 ⊢
  have hrc_ne_zero : rcCap ≠ 0 := by omega
  simp only [hrc_ne_zero, ↓reduceIte, show 104 * 5 = 520 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x18
  -- Dispatch `rcCap = 5` (call `grow_one`) vs `rcCap > 5` (skip `grow_one`), then hand off to `bug21_td_stage2b_ok`!
  let pa3_base := pa2 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
  let sa3_base := sa2 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
  have hmt8 : (rb1.x24.truncate 32).truncate 8 = messageTypeByte msgType := by
    rw [← hrb_x24]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hcp_bnd64 : copyPtr.toNat + 33 ≤ 2 ^ 64 := by dsimp only [copyPtr, rbAl]; omega
  sym_branch hcmp
  · -- `rcCap ≠ 5`, so `5 < rcCap`!
    have hgt5 : 5 < rcCap := by
      have hne : (5#64 : BitVec 64) ≠ BitVec.ofNat 64 rcCap := bne_iff_ne.mp hcmp
      have hneN : 5 ≠ rcCap := fun heq => hne (by subst heq; rfl)
      omega
    refine reaches_exit_b21Sub b21Win0a44Atom 0xa44 0xa68#64 ?_
    sym_bind_regs rbSkip
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (reaches_drop_dead (bug21_td_stage2b_ok m F K pops sops abortPre hpl hctx hm pext sext
        senderPtr smPtr sp serPtr copyPtr rcBuf dqS dqSm sm msgType (rb1.x24.truncate 32)
        senderName senderDev32 tr oldSc rk2Bs recvCk sendCk clamped padRs4 ckPb32
        rcCap pa3_base sa3_base capRem rbSkip
        hsp_al hsp_bnd hcap_rem hsn_len hmt8 hrc5 hrk2_len hpadRs4 hckPb_len hcp_ne hcp_bnd64 hser_ne
        hgt5 hrc_lt hrc_mul hrc_ne0 hrc_al hrc_bnd
        (by dsimp only [pa3_base]; omega) (by dsimp only [sa3_base]; omega)
        hallowCmk hchOk hmf_le hcmkDom hcmkPanic
        rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rbSkip, rck36]; simp) rfl))
  · -- `rcCap = 5`, call `RawVec<Chain>::grow_one`!
    have hrc5_eq : rcCap = 5 := by
      have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hcmp)
      rw [show (5#64 : BitVec 64).toNat = 5 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at h1; omega
    subst hrc5_eq
    sym_steps to 0x20
    -- Relocate `ProtoChainSliceOwn` to raw `520` B via `ireloc_protoChainSlice`!
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
      (sepConj_mono_left _ (ireloc_protoChainSlice m.Block oldChs (by rw [hold_len]; decide) rcBuf))) ?_
    sym_open_inv as ⟨oldBs, B_old, holdBs_len, holdBs_wand⟩
    rw [hold_len, show 104 * 5 = 520 from rfl] at holdBs_len holdBs_wand
    rw [show 104 * (5 - 5) = 520 - oldBs.length by omega,
        show (520#64 : BitVec 64) = BitVec.ofNat 64 oldBs.length by rw [holdBs_len]]
    sym_call (liftB21SymOk b21Win0a44Atom 0xa44
      (pext.grow_one_chain_ok (sp + 0x38#64) rcBuf 5 oldBs pa3_base sa3_base (by decide)))
    sym_open_inv as ⟨rcCap', rcBuf', pa3, sa3, hgt5, hlt', hmul', hne', hal', hbnd', hpa3, hsa3⟩
    rw [holdBs_len]
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl)
      (sepConj_mono_left _ (holdBs_wand rcBuf' (by omega)))) ?_
    rw [show 104 * rcCap' - 520 = 104 * (rcCap' - 5) by omega]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (reaches_exit_b21Sub b21Win0a44Atom 0xa44 0xa68#64 ?_)
    sym_bind_regs rbGrown
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (reaches_drop_dead (bug21_td_stage2b_ok m F K pops sops abortPre hpl hctx hm pext sext
        senderPtr smPtr sp serPtr copyPtr rcBuf' dqS dqSm sm msgType (rb1.x24.truncate 32)
        senderName senderDev32 tr oldSc rk2Bs recvCk sendCk clamped padRs4 ckPb32
        rcCap' pa3 sa3 capRem rbGrown
        hsp_al hsp_bnd hcap_rem hsn_len hmt8 hrc5 hrk2_len hpadRs4 hckPb_len hcp_ne hcp_bnd64 hser_ne
        hgt5 hlt' hmul' hne' hal' hbnd'
        (by dsimp only [pa3_base] at hpa3; omega) (by dsimp only [sa3_base] at hsa3; omega)
        hallowCmk hchOk hmf_le hcmkDom hcmkPanic
        rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rbGrown, rck36]; simp) rfl))

/-- Full AAPCS64 contract for `Natural/Bug21`'s mutated `try_decrypt_with_state<ratchet::Coins>`
(`bug21TryDecryptAtom`): diverges to `Outcome.aborted` (`post := fun _ _ => ⌜False⌝`). -/
theorem bug21_ratchet_try_decrypt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (hpl : Bug21TryDecryptPlacement pl) (hctx : ctx ⊢ Bug21TryDecryptCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (sext : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug21TryDecryptAtom.id) ctx
      (bug21TryDecryptSpec m F pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
        recipientName recipientDev32 tape physAvail slotsAvail) := by
  intro rb0 cap hsp0 hcap0
  dsimp only [bug21TryDecryptSpec]
  refine reaches_pure_4th fun hpre_p => ?_
  have hdom := hpre_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hphys := hpre_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslots := hpre_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.mono_post (fun _ => AtomSep.pure_elim False.elim)
      (bug21_td_stage1_ok m F K pops abortPre hpl hctx pext
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32
        tape physAvail slotsAvail rb0 cap hsp0 hcap0 hpre_p fun
          rb1 tr oldSc rk1Bs recvCk padRs4 pa1 sa1 hsp1 hx29 hx22 hx23 hx24 hx25 hx26 hx28
          hsp_al hsp_bnd htr_ok hrc5 hsc_some hcc1_ok hrk1_len hpadRs4 hpa1 hsa1 => ?_))
  exact bug21_td_stage2_ok m F K pops sops abortPre hpl hctx hm pext sext
    senderPtr smPtr nextPtr (rb0.sp - 0x5b0#64) dqS dqSm dqTape
    sd sm msgType senderName senderDev32 recipientName tape
    tr oldSc rk1Bs recvCk padRs4 pa1 sa1 (cap - 1456) rb1
    hsp1 hx29 hx22 hx23 hx24 hx25 hx26 hx28 hsp_al hsp_bnd
    (by dsimp only [bug21TryDecryptSpec, bug21TdStack] at hcap0; omega)
    hdom htr_ok hrc5 hsc_some hcc1_ok hrk1_len hpadRs4
    (by unfold bug21TdPhys at hphys; omega)
    (by unfold bug21TdSlots at hslots; omega)

end BugInjection.Proofs.Computational.NatTail.Bug21TryDecrypt2
