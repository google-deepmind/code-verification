/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDir1
import LibsignalBinary.Proofs.Cli.StoresDir2

/-!
# `PublicFiles::one_time_pre_key` Pooled Proof (`Cli.KeygenPublicOpk`)

Proves `cli_pub_one_time_pre_key_deser_atom_ok` (`78` insns) and its symbol wrapper over
full-range `.gib2` `DeserHeap0`. Steps the 240-byte stack frame calling `PreKeyRecord::public_key`,
`PublicKey::serialize`, 2-slice `slice::concat`, `__rust_dealloc`, `stores::decimal`,
`stores::path` (on `"one-time-pre-keys"`), `Dir::put::<String>`, and `__rust_dealloc`, then writes
`Ok(())` (`-2`) to `sretPtr`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPublicOpk

open Arm64 (leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails Reaches AbiCallOk MachineRegs
  CodeAtomLoaded RODataAtomLoaded regsOwn
  emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_nil ptsTo_append ptsTo_split_at_eq
  ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro pure_sepConj_intro_left sepConj_mono sepConj_mono_left
  bupd_intro bupd_mono bupd_sepConj bupd_frame_r emp_sepConj sepConj_emp pure_true
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.SignalSession (le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word ResultNeg2Own ResultNeg2AnyErrOwn PublicKeyAt PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenContracts
  preKeyRecordPublicKeySpec_frameX16 preKeyRecordPublicKeySpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDefs (oneTimePreKeysDirBytes dirUpsert)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresLoadedCtx CliStoresDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  rawVecGrowOneCap ptsToU64_pair_eq reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_ptsTo ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDir1 (
  rustVecU8Own_open_slice reaches_forget_vec_tail
)
open LibsignalBinary.Proofs.Cli.StoresDir2 (
  reaches_mat_uninit readSlice_leBytes64_pair leBytes128_word128_pair
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliPublicFilesOneTimePreKeyAtom cliPublicFilesOneTimePreKeySym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  KeygenPoolContracts DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400 dirPutStringPoolPhys dirPutStringPoolSlots6400
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  sliceConcat2DeserSpec_frameX16 sliceConcat2DeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  pubOpkPoolPhys pubOpkPoolSlots6400 cliPublicFilesOneTimePreKeyDeserSpec
)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_47Atom)

attribute [local simp]
  preKeyRecordPublicKeySpec_frameX16 preKeyRecordPublicKeySpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  sliceConcat2DeserSpec_frameX16 sliceConcat2DeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  readSlice_leBytes64_pair leBytes128_word128_pair

@[local simp] private theorem truncate32_zeroExtend64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

@[local simp] private theorem readSlice_leBytes128_pair_0 (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 16 = leBytes128 a := by
  unfold AtomSep.Pure.readSlice
  simp [List.take_left' (by simp : (leBytes128 a).length = 16)]

@[local simp] private theorem readSlice_leBytes128_pair_16 (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 16 16 = leBytes128 b := by
  unfold AtomSep.Pure.readSlice
  simp [List.drop_left' (by simp : (leBytes128 a).length = 16)]

@[local simp] private theorem leBytes128_word128_pair_0 (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0) = leBytes128 a := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 0) (by simp)]
  simp [List.take_left' (by simp : (leBytes128 a).length = 16)]

@[local simp] private theorem leBytes128_word128_pair_16 (a b : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16) = leBytes128 b := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 a ++ leBytes128 b) (off := 16) (by simp)]
  simp [List.drop_left' (by simp : (leBytes128 a).length = 16)]

private theorem publicKey_serialize_length (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

private theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  cases pk with
  | mk v =>
    cases v with
    | mk l hl =>
      simp only [PublicKey.serialize, PublicKey.deserialize, List.Vector.toList, ne_eq,
        not_true_eq_false, ↓reduceIte, hl, Nat.le_refl, ↓reduceDIte, List.take_of_length_le]

private theorem leBytes32_eq_le32 (x : BitVec 32) : leBytes32 x = le32 x := rfl

private theorem decimalBytes_len_pos (n : Nat) : 1 ≤ (decimalBytes n).length := by
  unfold decimalBytes
  split
  · simp
  · simp

private theorem decimalBytes_len_le_of_lt_pow10 :
    ∀ (k n : Nat), n < 10 ^ (k + 1) → (decimalBytes n).length ≤ k + 1
  | 0, n, h => by
    have h9 : n ≤ 9 := by omega
    rw [decimalBytes]; simp [h9]
  | k + 1, n, h => by
    rw [decimalBytes]
    by_cases h9 : n ≤ 9
    · simp [h9]
    · simp only [h9, ↓reduceIte, List.length_append, List.length_singleton]
      have hdiv : n / 10 < 10 ^ (k + 1) := by
        have hpow : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
        omega
      have ih := decimalBytes_len_le_of_lt_pow10 k (n / 10) hdiv
      omega

private theorem decimalBytes_u32_len_le_ten (id : BitVec 32) :
    (decimalBytes id.toNat).length ≤ 10 :=
  decimalBytes_len_le_of_lt_pow10 9 id.toNat (by have := id.isLt; omega)

private theorem rodata_opk_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
        oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes := by
  have hro : CliStoresLoadedCtx pl ⊢
      RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_47Atom pl := by
    unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel
  have hbytes : lanon_003f00a79e91920624d59726495b7b90_47Atom.bytes = oneTimePreKeysDirBytes := by
    decide
  have hsz : lanon_003f00a79e91920624d59726495b7b90_47Atom.size = oneTimePreKeysDirBytes.length := by
    decide
  refine Entails.trans hro ?_
  rw [AtomSep.pers_dup (RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_47Atom pl)]
  refine Entails.trans (AtomSep.sepConj_mono
    (roDataAtomLoaded_bounds lanon_003f00a79e91920624d59726495b7b90_47Atom pl)
    (roDataAtomLoaded_noRelocs (atom := lanon_003f00a79e91920624d59726495b7b90_47Atom) (pl := pl))) ?_
  rw [hbytes, hsz]
  exact AtomSep.pure_sepConj_elim_left fun ⟨_, hbnd⟩ =>
    pure_sepConj_intro_left (by omega) Entails.rfl

private theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp :=
  (congrArg AtomSep.pure (propext ⟨fun _ => trivial, fun _ => h⟩)).trans pure_true

private theorem publicKeyAt_as_qq (p : BitVec 64) (pk : PublicKey) (hp : p.toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt p .full pk =
      (ptsToU128 p .full (word128OfBytesLE pk.bytes.toList 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  dsimp only [PublicKeyAt]
  have hlen : pk.bytes.toList.length = 32 := by simp
  have hsplit := ptsTo_split_at_eq (base := p) (dq := .full) (bs := pk.bytes.toList) (k := 16)
    (by omega) (by omega)
  have h0 : leBytes128 (word128OfBytesLE pk.bytes.toList 0) = pk.bytes.toList.take 16 := by
    have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := pk.bytes.toList) (off := 0) (by omega)
    simpa [AtomSep.Pure.readSlice] using this
  have h1 : leBytes128 (word128OfBytesLE (pk.bytes.toList.drop 16) 0) = pk.bytes.toList.drop 16 := by
    have hlen16 : (pk.bytes.toList.drop 16).length = 16 := by simp [hlen]
    have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := pk.bytes.toList.drop 16) (off := 0) (by omega)
    simpa [AtomSep.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen16)] using this
  rw [pure_eq_emp hp, emp_sepConj, hsplit]
  unfold ptsToU128
  rw [h0, h1]

private theorem frame240_split (sp : BitVec 64) :
    ptsToUninit sp 240 =
      (ptsToUninit sp 24 ∗
        ptsToUninit (sp + 24#64) 16 ∗
        ptsToUninit (sp + 40#64) 16 ∗
        ptsToUninit (sp + 56#64) 4 ∗
        ptsToUninit (sp + 60#64) 4 ∗
        ptsToUninit (sp + 64#64) 32 ∗
        ptsToUninit (sp + 96#64) 32 ∗
        ptsToUninit (sp + 128#64) 48 ∗
        ptsToUninit (sp + 176#64) 64) := by
  rw [ptsToUninit_add (addr := sp) (m := 24) (n := 216) (by decide),
    ptsToUninit_add (addr := sp + 24#64) (m := 16) (n := 200) (by decide),
    ptsToUninit_add (addr := (sp + 24#64) + 16#64) (m := 16) (n := 184) (by decide),
    ptsToUninit_add (addr := ((sp + 24#64) + 16#64) + 16#64) (m := 4) (n := 180) (by decide),
    ptsToUninit_add (addr := (((sp + 24#64) + 16#64) + 16#64) + 4#64) (m := 4) (n := 176) (by decide),
    ptsToUninit_add (addr := ((((sp + 24#64) + 16#64) + 16#64) + 4#64) + 4#64) (m := 32) (n := 144) (by decide),
    ptsToUninit_add (addr := (((((sp + 24#64) + 16#64) + 16#64) + 4#64) + 4#64) + 32#64) (m := 32) (n := 112) (by decide),
    ptsToUninit_add (addr := ((((((sp + 24#64) + 16#64) + 16#64) + 4#64) + 4#64) + 32#64) + 32#64) (m := 48) (n := 64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem frame240_split_cs (sp : BitVec 64) :
    ptsToUninit (sp + 176#64) 64 =
      (ptsToUninit (sp + 176#64) 16 ∗
        ptsToUninit (sp + 192#64) 8 ∗
        ptsToUninit (sp + 200#64) 8 ∗
        ptsToUninit (sp + 208#64) 16 ∗
        ptsToUninit (sp + 224#64) 16) := by
  rw [ptsToUninit_add (addr := sp + 176#64) (m := 16) (n := 48) (by decide),
    ptsToUninit_add (addr := (sp + 176#64) + 16#64) (m := 8) (n := 40) (by decide),
    ptsToUninit_add (addr := ((sp + 176#64) + 16#64) + 8#64) (m := 8) (n := 32) (by decide),
    ptsToUninit_add (addr := (((sp + 176#64) + 16#64) + 8#64) + 8#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem grow_req_le_1g {n : Nat} (hn : n ≤ 256) :
    48 * rawVecGrowOneCap n ≤ 2 ^ 30 := by
  unfold rawVecGrowOneCap
  have hle : (2 * n).max 4 ≤ 512 := Nat.max_le.mpr ⟨by omega, by omega⟩
  omega

private theorem bupd_ptsTo_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

private theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj C D)

private theorem bupd_reclaim_result48 (spF : BitVec 64)
    (tag : BitVec 64) (q0 q1 : BitVec 128) (pad : List (BitVec 8)) (hpad : pad.length = 8) :
    (ptsToU64 (spF + 128#64) .full tag ∗
      ptsToU128 (spF + 136#64) .full q0 ∗
      ptsToU128 ((spF + 136#64) + 16#64) .full q1 ∗
      ptsTo (spF + 168#64) .full pad) ⊢
    |==> (ptsToUninit (spF + 128#64) 24 ∗ ptsToUninit (spF + 152#64) 24) := by
  have h1 : (ptsToU64 (spF + 128#64) .full tag ∗ ptsToU128 (spF + 136#64) .full q0) ⊢
      |==> ptsToUninit (spF + 128#64) 24 := by
    rw [ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 16) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by bv_omega]
    exact bupd_pair (bupd_ptsTo_uninit (by simp)) (bupd_ptsTo_uninit (by simp))
  have h2 : (ptsToU128 ((spF + 136#64) + 16#64) .full q1 ∗ ptsTo (spF + 168#64) .full pad) ⊢
      |==> ptsToUninit (spF + 152#64) 24 := by
    rw [show (spF + 136#64) + 16#64 = spF + 152#64 by bv_omega,
      ptsToUninit_add (addr := spF + 152#64) (m := 16) (n := 8) (by decide),
      show (spF + 152#64) + 16#64 = spF + 168#64 by bv_omega]
    exact bupd_pair (bupd_ptsTo_uninit (by simp)) (bupd_ptsTo_uninit hpad)
  exact Entails.trans (by sep_perm) (bupd_pair h1 h2)

private theorem bupd_reclaim_opk_frame240 (spF : BitVec 64)
    (pk : PublicKey) (hsp64 : (spF + 64#64).toNat + 32 ≤ 2 ^ 64)
    (p0 l0 p1 l1 : BitVec 64) (preKeyId : BitVec 32)
    (dCapB : BitVec 64) (b136 b176 b192 b208 b224 : List (BitVec 8))
    (hb136 : b136.length = 16) (hb176 : b176.length = 16) (hb192 : b192.length = 8)
    (hb208 : b208.length = 16) (hb224 : b224.length = 16) :
    (ptsToUninit spF 24 ∗
      ptsToU64 (spF + 24#64) .full p0 ∗
      ptsToU64 ((spF + 24#64) + 8#64) .full l0 ∗
      ptsToU64 ((spF + 24#64) + 16#64) .full p1 ∗
      ptsToU64 ((spF + 24#64) + 24#64) .full l1 ∗
      ptsToUninit (spF + 56#64) 4 ∗
      ptsTo (spF + 60#64) .full (le32 preKeyId) ∗
      PublicKeyAt (spF + 64#64) .full pk ∗
      ptsToUninit (spF + 96#64) 24 ∗
      ptsToUninit (spF + 120#64) 8 ∗
      ptsToU64 (spF + 128#64) .full dCapB ∗
      ptsTo (spF + 136#64) .full b136 ∗
      ptsToUninit (spF + 152#64) 24 ∗
      ptsTo (spF + 176#64) .full b176 ∗
      ptsTo (spF + 192#64) .full b192 ∗
      ptsToUninit (spF + 200#64) 8 ∗
      ptsTo (spF + 208#64) .full b208 ∗
      ptsTo (spF + 224#64) .full b224) ⊢
    |==> ptsToUninit spF 240 := by
  have h24 : (ptsToU64 (spF + 24#64) .full p0 ∗ ptsToU64 ((spF + 24#64) + 8#64) .full l0) ⊢
      |==> ptsToUninit (spF + 24#64) 16 := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 8) (n := 8) (by decide)]
    exact bupd_pair (bupd_ptsTo_uninit (by simp)) (bupd_ptsTo_uninit (by simp))
  have h40 : (ptsToU64 ((spF + 24#64) + 16#64) .full p1 ∗ ptsToU64 ((spF + 24#64) + 24#64) .full l1) ⊢
      |==> ptsToUninit (spF + 40#64) 16 := by
    rw [show (spF + 24#64) + 16#64 = spF + 40#64 by bv_omega,
      show (spF + 24#64) + 24#64 = (spF + 40#64) + 8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 40#64) (m := 8) (n := 8) (by decide)]
    exact bupd_pair (bupd_ptsTo_uninit (by simp)) (bupd_ptsTo_uninit (by simp))
  have h60 : ptsTo (spF + 60#64) .full (le32 preKeyId) ⊢ |==> ptsToUninit (spF + 60#64) 4 :=
    bupd_ptsTo_uninit (by simp [le32])
  have h64 : PublicKeyAt (spF + 64#64) .full pk ⊢ |==> ptsToUninit (spF + 64#64) 32 := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp hsp64, emp_sepConj]
    exact bupd_ptsTo_uninit (by simp)
  have h96 : (ptsToUninit (spF + 96#64) 24 ∗ ptsToUninit (spF + 120#64) 8) ⊢
      |==> ptsToUninit (spF + 96#64) 32 := by
    rw [ptsToUninit_add (addr := spF + 96#64) (m := 24) (n := 8) (by decide),
      show (spF + 96#64) + 24#64 = spF + 120#64 by bv_omega]
    exact bupd_intro _
  have h128 : (ptsToU64 (spF + 128#64) .full dCapB ∗ ptsTo (spF + 136#64) .full b136 ∗
      ptsToUninit (spF + 152#64) 24) ⊢ |==> ptsToUninit (spF + 128#64) 48 := by
    rw [ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 40) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by bv_omega,
      ptsToUninit_add (addr := spF + 136#64) (m := 16) (n := 24) (by decide),
      show (spF + 136#64) + 16#64 = spF + 152#64 by bv_omega]
    exact bupd_pair (bupd_ptsTo_uninit (by simp)) (bupd_pair (bupd_ptsTo_uninit hb136) (bupd_intro _))
  have h176 : (ptsTo (spF + 176#64) .full b176 ∗ ptsTo (spF + 192#64) .full b192 ∗
      ptsToUninit (spF + 200#64) 8 ∗ ptsTo (spF + 208#64) .full b208 ∗
      ptsTo (spF + 224#64) .full b224) ⊢ |==> ptsToUninit (spF + 176#64) 64 := by
    rw [frame240_split_cs spF]
    exact bupd_pair (bupd_ptsTo_uninit hb176)
      (bupd_pair (bupd_ptsTo_uninit hb192)
        (bupd_pair (bupd_intro _)
          (bupd_pair (bupd_ptsTo_uninit hb208) (bupd_ptsTo_uninit hb224))))
  rw [frame240_split spF]
  refine Entails.trans (by sep_perm)
    (bupd_pair (bupd_intro _)
      (bupd_pair h24
        (bupd_pair h40
          (bupd_pair (bupd_intro _)
            (bupd_pair h60
              (bupd_pair h64
                (bupd_pair h96
                  (bupd_pair h128 h176))))))))

/-- Pooled `PublicFiles::one_time_pre_key` atom contract on `DeserHeap0` (`C10`). -/
theorem cli_pub_one_time_pre_key_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (pk : PublicKey) (privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id) ctx
      (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
        changed pk privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplR
  have _ := hrt
  have hcode : ctx ⊢ CodeAtomLoaded cliPublicFilesOneTimePreKeyAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hven34 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0x34
  have hven5c := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0x5c
  have hven84 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0x84
  have hven98 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0x98
  have hvena4 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0xa4
  have hvenc0 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0xc0
  have hvend0 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0xd0
  have hvene4 := hplK.no_veneers cliPublicFilesOneTimePreKeyAtom.id 0xe4
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [cliPublicFilesOneTimePreKeyDeserSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsret48, hch256, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2
  -- Extract `.rodata` for `"one-time-pre-keys"` from `CliStoresLoadedCtx`.
  have hctxRo : ctx ⊢
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
        oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes) ∗ ctx :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_left ctx (Entails.trans hctxS (rodata_opk_dir_ptsTo pl)))
  refine Reaches.mono_pre (P' :=
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
        oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes ∗ ctx ∗ regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp (1400 + 4960) ∗
        ptsToUninit rb0.x0 48 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn (MallocngBlock γ) rb0.x1 pathPtr pathLen .full changed ∗
        PreKeyRecordOwn (MallocngBlock γ) rb0.x2 dqRec pk.serialize privBytes preKeyId ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ hctxRo) (by sep_perm)
  refine Reaches.pure_left fun hopkDirBnd => ?_
  have hctx_with_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes) ⊢ ctx := AtomSep.sepConj_elim_left _ _
  have hcode_with_ro :
      (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes) ⊢ CodeAtomLoaded cliPublicFilesOneTimePreKeyAtom pl :=
    Entails.trans hctx_with_ro hcode
  -- Step prologue & `ldr w21, [x2, #0x30]` (unpacking `PreKeyRecordOwn` briefly to read `id`).
  sym_stack_alloc 240
  sym_step
  obtain ⟨spF, hspF⟩ : ∃ spF, rb0.sp - 240#64 = spF := ⟨_, rfl⟩
  rw [hspF]
  have hspF_lt : spF.toNat + 240 < 2 ^ 64 := by
    rw [← hspF]
    have hsp_lt := rb0.sp.isLt
    have hsub : (rb0.sp - 240#64).toNat = rb0.sp.toNat - 240 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
    omega
  have hspF_off : ∀ n : Nat, n ≤ 240 → (spF + BitVec.ofNat 64 n).toNat = spF.toNat + n := by
    intro n hn
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  sep_rw [Entails.of_eq (frame240_split spF)]
  sep_rw [Entails.of_eq (frame240_split_cs spF)]
  sep_rw [Entails.of_eq (by unfold PreKeyRecordOwn; rfl : PreKeyRecordOwn (MallocngBlock γ) rb0.x2 dqRec pk.serialize privBytes preKeyId = _)]
  sym_open_inv as ⟨recPad, hrec56, hrecPad⟩
  sym_steps to 0x34
  -- Re-fold `PreKeyRecordOwn` and call `PreKeyRecord::public_key`.
  have hfold_rec :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own (MallocngBlock γ) rb0.x2 dqRec pk.serialize ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own (MallocngBlock γ) (rb0.x2 + 24#64) dqRec privBytes ∗
        ptsToU32 (rb0.x2 + 48#64) dqRec preKeyId ∗
        ptsTo (rb0.x2 + 52#64) dqRec recPad) ⊢
      PreKeyRecordOwn (MallocngBlock γ) rb0.x2 dqRec pk.serialize privBytes preKeyId := by
    unfold PreKeyRecordOwn
    refine Entails.trans ?_ (sepExists_intro _ recPad)
    exact pure_sepConj_intro_left ⟨hrec56, hrecPad⟩ Entails.rfl
  sep_rw [hfold_rec]
  have hsp128_48 : (spF + 128#64).toNat + 48 ≤ 2 ^ 64 := by
    have := hspF_off 128 (by decide); omega
  have hpkSer_len : pk.serialize.length = 33 := publicKey_serialize_length pk
  have hpkSer_lt63 : pk.serialize.length < 2 ^ 63 := by omega
  sym_call (proto.pre_key_record_public_key_ok (spF + 128#64) rb0.x2 dqRec pk.serialize privBytes preKeyId)
  -- Unpack `ResultNeg2Own ... (PublicKey.deserialize pk.serialize)` = `.ok pk`.
  rw [publicKey_deserialize_serialize pk]
  sep_rw [Entails.of_eq (show ResultNeg2Own (MallocngBlock γ) 32 PublicKeyAt (spF + 128#64) .full (.ok pk) =
      (∃ₛ pad : List (BitVec 8),
        ⌜(spF + 128#64).toNat + 48 ≤ 2 ^ 64 ∧ 32 ≤ 40 ∧ pad.length = 40 - 32⌝ ∗
        ptsToU64 (spF + 128#64) .full resultOkNeg2Word ∗
        PublicKeyAt ((spF + 128#64) + 8#64) .full pk ∗
        ptsTo ((spF + 128#64) + BitVec.ofNat 64 (8 + 32)) .full pad) from rfl)]
  sym_open_inv as ⟨resPad, _, _, hresPad⟩
  have hsp136_32 : (spF + 136#64).toNat + 32 ≤ 2 ^ 64 := by
    have := hspF_off 136 (by decide); omega
  rw [show (spF + 128#64) + 8#64 = spF + 136#64 by bv_omega,
    show (spF + 128#64) + BitVec.ofNat 64 (8 + 32) = spF + 168#64 by bv_omega,
    publicKeyAt_as_qq (spF + 136#64) pk hsp136_32]
  dsimp only [resultOkNeg2Word]
  sym_steps to 0x5c
  -- Pack `PublicKeyAt (spF + 64#64)` and call `PublicKey::serialize`.
  have hsp64_32 : (spF + 64#64).toNat + 32 ≤ 2 ^ 64 := by
    have := hspF_off 64 (by decide); omega
  have hpk64 : (ptsTo (spF + 64#64) .full
      (leBytes128 (word128OfBytesLE pk.bytes.toList 0) ++
        leBytes128 (word128OfBytesLE (pk.bytes.toList.drop 16) 0))) ⊢
      PublicKeyAt (spF + 64#64) .full pk := by
    rw [publicKeyAt_as_qq (spF + 64#64) pk hsp64_32]
    unfold ptsToU128
    have hsp := ptsTo_append (addr := spF + 64#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE pk.bytes.toList 0))
      (bs2 := leBytes128 (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) (by simp)
    have hlen16 : (leBytes128 (word128OfBytesLE pk.bytes.toList 0)).length = 16 := by simp
    rw [hsp, hlen16]
    exact Entails.rfl
  sep_rw [hpk64]
  have hp33 : poolAllocPhys 33 ≤ remPhys := by
    unfold pubOpkPoolPhys at hphys; omega
  have hs33 : poolAllocSlots6400 33 ≤ remSlots6400 := by
    unfold pubOpkPoolSlots6400 at hslots; omega
  sym_call (proto.public_key_serialize_ok (spF + 64#64) .full pk
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  -- Open `BoxSliceRegsOwn` returned in `(rb_ret.x0, rb_ret.x1)`.
  obtain ⟨pkSerPtr, hpkSerPtr⟩ : ∃ p, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
  rw [hpkSerPtr]
  sep_rw [Entails.of_eq (by unfold BoxSliceRegsOwn; rfl : BoxSliceRegsOwn (MallocngBlock γ) pkSerPtr rb_ret.x1 pk.serialize = _)]
  sym_open_inv as ⟨_, hserNe0, hserBnd, hserLen⟩
  rw [hpkSer_len] at hserLen
  simp only [hpkSer_len, show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [hserLen]
  sym_steps to 0x84
  -- Prepare 2-slice `slice::concat` call at `spF + 24#64`.
  have hsp24_32 : (spF + 24#64).toNat + 32 ≤ 2 ^ 64 := by
    have := hspF_off 24 (by decide); omega
  have hsp0_24 : spF.toNat + 24 ≤ 2 ^ 64 := by omega
  have hsp60_4 : (spF + 60#64).toNat + (le32 preKeyId).length ≤ 2 ^ 64 := by
    have := hspF_off 60 (by decide); simp [le32]; omega
  rw [show (leBytes32 preKeyId) = le32 preKeyId from leBytes32_eq_le32 preKeyId]
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 24#64) (spF + 60#64) 4#64).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 40#64) pkSerPtr 33#64).symm]
  rw [show (spF + 24#64) + 8#64 = spF + 32#64 by bv_omega,
    show (spF + 40#64) + 8#64 = spF + 48#64 by bv_omega]
  have hlen4_bv : BitVec.ofNat 64 (le32 preKeyId).length = 4#64 := rfl
  have hlen33_bv : BitVec.ofNat 64 pk.serialize.length = 33#64 := by rw [hpkSer_len]
  have htot37 : (le32 preKeyId).length + pk.serialize.length = 37 := by
    simp [le32, hpkSer_len]
  have hp37 : poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) ≤
      remPhys - poolAllocPhys 33 := by
    rw [htot37]; unfold pubOpkPoolPhys at hphys; omega
  have hs37 : poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) ≤
      remSlots6400 - poolAllocSlots6400 33 := by
    rw [htot37]; unfold pubOpkPoolSlots6400 at hslots; omega
  rw [← hlen4_bv, ← hlen33_bv]
  sym_call (pool.slice_concat2_ok spF (spF + 24#64) (spF + 60#64) pkSerPtr .full .full .full
    (le32 preKeyId) pk.serialize gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33))
  -- Step to `__rust_dealloc` of `pk.serialize` (`33` B, non-zero).
  rw [hlen33_bv]
  sym_steps to 0x98
  refine reaches_forget_ptsTo pkSerPtr 33 (by sep_frame; exact Entails.rfl) hpkSer_len ?_
  sym_call (pool.rust_dealloc_ok pkSerPtr 33 gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length))
    (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length)))
  -- Reclaim `[spF + 128 .. spF + 176]` back to `ptsToUninit (spF + 128) 24 ∗ ptsToUninit (spF + 152) 24` for `decimal`.
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono (bupd_reclaim_result48 spF _ _ _ resPad (by omega)) Entails.rfl)
        (bupd_frame_r _ _)) ?_)
  sym_steps to 0xa4
  have hsp128_24 : (spF + 128#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hpDec : DECIMAL_POOL_PHYS ≤
      remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) := by
    rw [htot37]; unfold pubOpkPoolPhys at hphys; omega
  have hsDec : DECIMAL_POOL_SLOTS6400 ≤
      remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) := by
    rw [htot37]; unfold pubOpkPoolSlots6400 at hslots; omega
  sym_call (pool.decimal_ok (spF + 128#64) preKeyId gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length))
    (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length)))
  -- Open `RustVecU8Own` at `spF + 128#64` for `ldp x21, x4, [x29, #-0x28]`.
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 128#64) .full (decimalBytes preKeyId.toNat)]
  sym_open_inv as ⟨dCap, dBuf, _, hdLe, hd63, hdNe0, hdCapBnd, hdSliceBnd⟩
  rw [show (spF + 128#64) + 8#64 = spF + 136#64 by bv_omega,
    show (spF + 128#64) + 16#64 = spF + 144#64 by bv_omega]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 136#64) dBuf (BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length))]
  -- Reclaim `[spF + 96 .. spF + 128]` into `ptsToUninit (spF + 96) 24 ∗ ptsToUninit (spF + 120) 8` for `path`.
  refine reaches_forget_ptsTo (spF + 96#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [ptsToUninit_add (addr := spF + 96#64) (m := 24) (n := 8) (by decide),
    show (spF + 96#64) + 24#64 = spF + 120#64 by bv_omega]
  sym_steps to 0xc0
  -- Call `stores::path("one-time-pre-keys", &decimal(id))`.
  have hsp96_24 : (spF + 96#64).toNat + 24 ≤ 2 ^ 64 := by
    have := hspF_off 96 (by decide); omega
  have hdLenPos : 1 ≤ (decimalBytes preKeyId.toNat).length := decimalBytes_len_pos preKeyId.toNat
  have hdLen10 : (decimalBytes preKeyId.toNat).length ≤ 10 := decimalBytes_u32_len_le_ten preKeyId
  have hopkLen : oneTimePreKeysDirBytes.length = 17 := rfl
  have hpathPhysEq : pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length =
      pathPoolPhys oneTimePreKeysDirBytes.length 10 := by
    unfold pathPoolPhys; rw [hopkLen]
    have hcap1 : Nat.max 8 (2 * 17) = 34 := rfl
    simp only [hcap1, show 17 + 1 + (decimalBytes preKeyId.toNat).length ≤ 34 by omega,
      show 17 + 1 + 10 ≤ 34 by decide, ↓reduceIte]
  have hpathSlotsEq : pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length =
      pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 := by
    unfold pathPoolSlots6400; rw [hopkLen]
    have hcap1 : Nat.max 8 (2 * 17) = 34 := rfl
    simp only [hcap1, show 17 + 1 + (decimalBytes preKeyId.toNat).length ≤ 34 by omega,
      show 17 + 1 + 10 ≤ 34 by decide, ↓reduceIte]
  have hpPath : pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length ≤
      remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) - DECIMAL_POOL_PHYS := by
    rw [hpathPhysEq, htot37]; unfold pubOpkPoolPhys at hphys; omega
  have hsPath : pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length ≤
      remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) - DECIMAL_POOL_SLOTS6400 := by
    rw [hpathSlotsEq, htot37]; unfold pubOpkPoolSlots6400 at hslots; omega
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) = 17#64 from rfl]
  sym_call (pool.path_ok (spF + 96#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) dBuf .discarded .full
    oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat) gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) - DECIMAL_POOL_PHYS)
    (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) - DECIMAL_POOL_SLOTS6400))
  -- Call `Dir::put::<String>(pubDirPtr, pathStrPtr, fileVecPtr)`.
  sym_steps to 0xd0
  have hgrowLe : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 :=
    grow_req_le_1g hch256
  have hpPut : dirPutStringPoolPhys changed.length ≤
      remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) -
        DECIMAL_POOL_PHYS - pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length := by
    rw [hpathPhysEq, htot37]; unfold pubOpkPoolPhys at hphys; omega
  have hsPut : dirPutStringPoolSlots6400 changed.length ≤
      remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) -
        DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length := by
    rw [hpathSlotsEq, htot37]; unfold pubOpkPoolSlots6400 at hslots; omega
  sym_call (pool.dir_put_string_ok rb0.x1 pathPtr (spF + 96#64) spF pathLen changed
    (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)) (le32 preKeyId ++ pk.serialize)
    gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) -
      DECIMAL_POOL_PHYS - pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length)
    (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) -
      DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length))
  -- Free `decimal` buffer (`dCap ≥ 1`, so `cbz` is not taken).
  have hdCapNe0 : dCap ≠ 0 := by omega
  have hdCapBvNe0 : (BitVec.ofNat 64 dCap == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz; exact hdCapNe0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
  sym_steps to 0xe4
  refine reaches_forget_vec_tail hdCapNe0 hdLe (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_call (pool.rust_dealloc_ok dBuf dCap gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) -
      DECIMAL_POOL_PHYS - pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length -
      dirPutStringPoolPhys changed.length)
    (remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) -
      DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length -
      dirPutStringPoolSlots6400 changed.length))
  -- Write `Ok(())` tag `-2#64` to `[x19]` (`sretPtr`) and restore stack & return.
  rw [ptsToUninit_add (addr := rb0.x0) (m := 8) (n := 40) (by decide)]
  sym_steps
  -- Forget all scratch stack slots back to `ptsToUninit spF 240` in one batched `bupd`.
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono (bupd_reclaim_opk_frame240 spF pk hsp64_32 _ _ _ _ preKeyId _ _ _ _ _ _
        (by simp) (by simp) (by simp) (by simp) (by simp)) Entails.rfl)
        (bupd_frame_r _ _)) ?_)
  rw [← hspF]
  simp only [BitVec.sub_add_cancel]
  sym_stack_free
  refine reaches_mat_uninit (rb0.x0 + 8#64) 40 (by sep_frame; exact Entails.rfl) fun sretPad hsretPad => ?_
  have hresOk :
      (ptsToU64 rb0.x0 .full resultOkNeg2Word ∗ ptsTo (rb0.x0 + 8#64) .full sretPad) ⊢
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) rb0.x0 .full (some ()) := by
    unfold ResultNeg2AnyErrOwn
    refine Entails.trans ?_ (sepExists_intro _ sretPad)
    refine pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad⟩ ?_
    simp only [Nat.add_zero, emp_sepConj]; exact Entails.rfl
  sep_rw [hresOk]
  have hpFinal : remPhys - pubOpkPoolPhys changed.length ≤
      remPhys - poolAllocPhys 33 - poolAllocPhys ((le32 preKeyId).length + pk.serialize.length) -
        DECIMAL_POOL_PHYS - pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length -
        dirPutStringPoolPhys changed.length := by
    rw [hpathPhysEq, htot37]; unfold pubOpkPoolPhys; omega
  have hsFinal : remSlots6400 - pubOpkPoolSlots6400 changed.length ≤
      remSlots6400 - poolAllocSlots6400 33 - poolAllocSlots6400 ((le32 preKeyId).length + pk.serialize.length) -
        DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length -
        dirPutStringPoolSlots6400 changed.length := by
    rw [hpathSlotsEq, htot37]; unfold pubOpkPoolSlots6400; omega
  sep_rw [deserHeap0_mono γ pl hpFinal hsFinal]
  sym_ret

/-- Symbol-addressed `PublicFiles::one_time_pre_key` contract (`0-sorry` wrapper). -/
theorem cli_pub_one_time_pre_key_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (pk : PublicKey) (privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliPublicFilesOneTimePreKeySym) ctx
      (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
        changed pk privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pub_one_time_pre_key]
  exact cli_pub_one_time_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool proto
    sretPtr pubDirPtr pathPtr recPtr pathLen dqRec changed pk privBytes preKeyId
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenPublicOpk
