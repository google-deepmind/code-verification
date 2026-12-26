/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1

/-!
# `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` Spec & Helpers (`Cli.StoresKyber3a`)

Defines `markKyberPreKeyUsedPollSpec` (`279i`) and proves `sret48` packing, `.rodata` overlap,
arithmetic, and `hasChunk37` step helpers in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac SepProp Entails fsTreeOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_zero ptsToUninit_add sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeStringTag PublicKeyAt
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes
  DirValidRead dirGetOpt dirUpsert hasChunk37 PollReadyUnitResultOwn BoxedFuture32MarkKyberOwn
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (leBytes64_word64_exact split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (reusedBaseKeyBytes malformedFileBytes)

/-! ## 1. Specification & Budget Constants -/

@[expose] def MARK_KYBER_AUX_PHYS : Nat := 2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + 6 * IO_STEP_PHYS
@[expose] def MARK_KYBER_AUX_SLOTS : Nat := 2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + 6 * IO_STEP_SLOTS

@[expose] def markKyberUsedRes (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id signedId : BitVec 32) (baseKey : PublicKey) :
    Bool × List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) :=
  let nm := decimalBytes id.toNat
  match dirGetOpt entries dirBytes0 ch0 nm with
  | none => (false, ch0, ch1)
  | some (_ :: _) => (true, dirUpsert ch0 nm [], ch1)
  | some [] =>
    let bkFile := nm ++ baseKeysSuffixBytes
    match dirGetOpt entries dirBytes1 ch1 bkFile with
    | none => (false, ch0, ch1)
    | some seen =>
      let used := leBytes32 signedId ++ baseKey.serialize
      if seen.length % 37 != 0 then (false, ch0, ch1)
      else if hasChunk37 seen used then (false, ch0, ch1)
      else (true, ch0, dirUpsert ch1 bkFile (seen ++ used))

@[expose] def markKyberPreKeyUsedPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64)
    (dqPath0 dqPath1 dqBk dqFs : Dfrac) (tree : FsTree)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    let grow0 := 48 * rawVecGrowOneCap ch0.length; let grow1 := 48 * rawVecGrowOneCap ch1.length
    let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
    let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      grow0 ≤ MAX_MALLOC_REQ ∧ grow1 ≤ MAX_MALLOC_REQ ∧
      DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 (nm ++ baseKeysSuffixBytes) ∧
      MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail ∧ MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 0#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let grow0 := 48 * rawVecGrowOneCap ch0.length; let grow1 := 48 * rawVecGrowOneCap ch1.length
    let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
    let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
    let (ok, ch0', ch1') := markKyberUsedRes tree.entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
    PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))

#derive_abi_frames markKyberPreKeyUsedPollSpec

/-! ## 2. Arithmetic, Byte-Split, `.rodata` Overlap, & `sret48` Packing Helpers -/

theorem mallocPhysCost_le_two_io_step {req : Nat} (hle : req ≤ 2 * (FILE_CAP + 36)) :
    mallocPhysCost req ≤ 2 * IO_STEP_PHYS := by
  have hfc : FILE_CAP = 2097152 := rfl; have hsp : IO_STEP_PHYS = 2200000 := rfl
  unfold mallocPhysCost; by_cases hlt : req < VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · simp only [hlt, ↓reduceIte]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem reallocPhysCost_le_two_io_step {req : Nat} (hle : req ≤ 2 * (FILE_CAP + 36)) :
    reallocPhysCost req ≤ 2 * IO_STEP_PHYS := mallocPhysCost_le_two_io_step hle

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes32; rfl
theorem ldp32_pair_fst (a b : BitVec 32) : word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a := by
  rw [readSlice_leBytes32_pair]; simp
theorem ldp32_pair_snd (a b : BitVec 32) : word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b := by
  rw [readSlice_leBytes32_pair]; simp

theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd

theorem ptsTo_leBytes64_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)

theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]

theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem split_ptsTo_byte (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 1 + n) (_hbnd : 1 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full (bs.drop 1)) := by
  cases bs with
  | nil => exfalso; simp at hlen; omega
  | cons b rest => simpa [ptsToU8] using ptsTo_append_full p [b] rest (by simp at hlen ⊢; omega)

private theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 2 + n) (_hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU16 p .full (word16OfBytesLE bs 0) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have hbs := (List.take_append_drop 2 bs).symm
  have hw : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append_full p (bs.take 2) (bs.drop 2) (by simp [hlen]; omega)
  unfold ptsToU16; rw [← hbs, show (bs.take 2).length = 2 by simp [hlen], ← hw] at happ; exact happ

private theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (_hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hbs := (List.take_append_drop 4 bs).symm
  have hw : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append_full p (bs.take 4) (bs.drop 4) (by simp [hlen]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hlen], ← hw] at happ; exact happ

private theorem getD_drop (bs : List (BitVec 8)) (k : Nat) : (bs.drop k).getD 0 0#8 = bs.getD k 0#8 := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => cases bs with | nil => simp | cons _ t => exact ih t

theorem ptsTo_split40_unaligned (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU8 (p + 24#64) .full (bs.getD 24 0#8) ∗
       ptsToU32 (p + 25#64) .full (word32OfBytesLE (bs.drop 25) 0) ∗ ptsToU16 (p + 29#64) .full (word16OfBytesLE (bs.drop 29) 0) ∗
       ptsToU8 (p + 31#64) .full (bs.getD 31 0#8) ∗ ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) h, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [h]),
    split_ptsTo_byte (((p + 8#64) + 8#64) + 8#64) (n := 15) (by simp [h]),
    split_ptsTo_word32 ((((p + 8#64) + 8#64) + 8#64) + 1#64) (n := 11) (by simp [h]),
    split_ptsTo_word16 (((((p + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) (n := 9) (by simp [h]),
    split_ptsTo_byte ((((((p + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) + 2#64) (n := 8) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd, getD_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hw : ptsTo (p + 32#64) .full (bs.drop 32) = ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) := by
    unfold ptsToU64; rw [leBytes64_word64_exact (xs := bs.drop 32) (by simp [h])]
  rw [hw]

private theorem fuse_tail16_sret32 (p : BitVec 64) {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} {w64 : BitVec 64} :
    (ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      ptsTo (p + 32#64) .full (((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 16 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 32#64) _ (leBytes64 w64) (hb (by simp [leBytes32, leBytes16, leBytes64])),
    show (((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) : List _).length = 8 from rfl,
    ptsTo_append_full (p + 32#64) _ [b7] (hb (by simp [leBytes32, leBytes16])),
    show ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) : List _).length = 7 from rfl,
    ptsTo_append_full (p + 32#64) _ (leBytes16 v16) (hb (by simp [leBytes32, leBytes16])),
    show ([b0] ++ leBytes32 v32 : List _).length = 5 from rfl,
    ptsTo_append_full (p + 32#64) [b0] (leBytes32 v32) (hb (by simp [leBytes32]))]
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem pack_sret48_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 w64 : BitVec 64} {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗
      ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      PollReadyUnitResultOwn block p true := by
  sep_rw [fuse_tail16_sret32 p]
  let t16 := ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64
  have ht16 : t16.length = 16 := rfl
  let t40 := ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ t16
  have ha : (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full t16) ⊢ ptsTo (p + 8#64) .full t40 := by
    dsimp only [t40]
    rw [ptsTo_append_full (p + 8#64) _ t16 (by simp [ht16]), show ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3 : List _).length = 24 from rfl,
      ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (by simp), show (leBytes64 w1 ++ leBytes64 w2 : List _).length = 16 from rfl,
      ptsTo_append_full (p + 8#64) (leBytes64 w1) (leBytes64 w2) (by simp), leBytes64_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [ha]; unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ t40); exact pure_sepConj_intro_left ⟨hp, rfl⟩ (by sep_perm)

theorem pack_sret48_with_string (block : BitVec 64 → Nat → SepProp) (p strPtr : BitVec 64)
    (tag : Nat) (strBytes : List (BitVec 8)) {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} {w64 : BitVec 64}
    (hp : p.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (hstr_ne : strBytes.length ≠ 0)
    (hstr_lt : strBytes.length < 2 ^ 63) (hptr_ne : strPtr ≠ 0#64) (hptr_bnd : strPtr.toNat + strBytes.length ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
      ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗ ptsTo (p + 16#64) .full (leBytes64 strPtr) ∗
      ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗ ptsTo strPtr .full strBytes ∗ block strPtr strBytes.length ∗
      ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      PollReadyUnitResultOwn block p false := by
  sep_rw [fuse_tail16_sret32 p]
  let t16 := ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64
  have hvec : (ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗
      ptsTo (p + 16#64) .full (leBytes64 strPtr) ∗ ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗
      ptsTo strPtr .full strBytes ∗ block strPtr strBytes.length) ⊢ RustVecU8Own block (p + 8#64) .full strBytes := by
    unfold RustVecU8Own ptsToU64
    apply Entails.trans _ (sepExists_intro _ strBytes.length); apply Entails.trans _ (sepExists_intro _ strPtr)
    simp only [hstr_ne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, ptsTo_add_assoc, BitVec.reduceAdd]
    have hp8 : (p + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change p.toNat + 8 < _; omega)]; change p.toNat + 8 + 24 ≤ _; omega
    exact pure_sepConj_intro_left ⟨hp8, Nat.le_refl _, hstr_lt, hptr_ne, hptr_bnd⟩ (by sep_cancel)
  sep_rw [hvec]; unfold PollReadyUnitResultOwn SignalProtocolErrorAnyOwn; simp only [Bool.false_eq_true, ↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ (.withString tag strBytes t16))
  dsimp only [SignalProtocolErrorValOwn]; unfold ptsToU64; exact pure_sepConj_intro_left ⟨hp, htag, rfl⟩ (by sep_perm)

theorem fuse_split40_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 32#64) .full [bs.getD 24 0#8] ∗
      ptsTo (p + 33#64) .full (leBytes32 (word32OfBytesLE (bs.drop 25) 0)) ∗
      ptsTo (p + 37#64) .full (leBytes16 (word16OfBytesLE (bs.drop 29) 0)) ∗ ptsTo (p + 39#64) .full [bs.getD 31 0#8] ∗
      ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE (bs.drop 32) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h40 := (ptsTo_split40_unaligned (p + 8#64) h).symm
  unfold ptsToU8 ptsToU16 ptsToU32 ptsToU64 at h40; simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

theorem bv_repack_b0 (b0 : BitVec 8) : (BitVec.zeroExtend 64 b0).truncate 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi,
    decide_eq_true (by omega : i < 64), Bool.true_and]

theorem bv_repack_v32 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    ((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)).truncate 32 = v32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_true (by omega : i < 64),
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]

theorem bv_repack_v16 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)) >>> 32).truncate 16 = v16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv32 : v32.getLsbD (32 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, decide_eq_true (by omega : 32 + i < 64), decide_eq_false (by omega : ¬ (32 + i < 32)),
    show 32 + i - 32 = i by omega, decide_eq_true (by omega : i < 64), decide_eq_true (by omega : i < 32),
    hv32, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false]

theorem bv_repack_b7 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)) >>> 48).truncate 8 = b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv32 : v32.getLsbD (48 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv16 : v16.getLsbD (16 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v16.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, decide_eq_true (by omega : 48 + i < 64), decide_eq_false (by omega : ¬ (48 + i < 32)),
    show 48 + i - 32 = 16 + i by omega, decide_eq_true (by omega : 16 + i < 64),
    decide_eq_true (by omega : 16 + i < 32), decide_eq_false (by omega : ¬ (16 + i < 16)),
    show 16 + i - 16 = i by omega, decide_eq_true (by omega : i < 32), decide_eq_true (by omega : i < 64),
    hv32, hv16, Bool.not_false, Bool.true_and, Bool.false_or]

theorem bupd_prep_overlap (strPtr w0 : BitVec 64) (k : Nat) (hk : k + 8 ≤ 15 := by decide) :
    (ptsTo strPtr .full (leBytes64 w0) ∗ ptsToUninit (strPtr + 8#64) k) ⊢
      |==> (ptsTo strPtr .full ((leBytes64 w0).take k) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 k) 8) := by
  have hsplit : ptsTo strPtr .full (leBytes64 w0) =
      (ptsTo strPtr .full ((leBytes64 w0).take k) ∗ ptsTo (strPtr + BitVec.ofNat 64 k) .full ((leBytes64 w0).drop k)) := by
    have ht := (List.take_append_drop k (leBytes64 w0)).symm
    have hl1 : ((leBytes64 w0).take k).length = k := by rw [List.length_take, leBytes64_len]; omega
    have happ := ptsTo_append_full strPtr ((leBytes64 w0).take k) ((leBytes64 w0).drop k)
      (by rw [List.length_take, List.length_drop, leBytes64_len]; omega)
    rw [← ht, hl1] at happ; exact happ
  rw [hsplit]
  have hf := AtomSep.ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 k) ((leBytes64 w0).drop k)
  rw [List.length_drop, leBytes64_len] at hf
  refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono hf Entails.rfl) ?_)
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  have hm := ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 k) (m := 8 - k) (n := k) (by omega)
  have h8 : (strPtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (8 - k) = strPtr + 8#64 := by
    rw [bv_add_ofNat, show k + (8 - k) = 8 by omega]
  rw [show 8 - k + k = 8 by omega, h8] at hm; rw [hm]; sep_perm

theorem merge_reused_bytes (strPtr : BitVec 64) :
    (ptsTo strPtr .full ((leBytes64 0x6220646573756572#64).take 7) ∗ ptsTo (strPtr + 7#64) .full (leBytes64 0x79656b2065736162#64)) ⊢
      ptsTo strPtr .full reusedBaseKeyBytes := by
  have heq : (leBytes64 0x6220646573756572#64).take 7 ++ leBytes64 0x79656b2065736162#64 = reusedBaseKeyBytes := rfl
  have happ := (ptsTo_append_full strPtr ((leBytes64 0x6220646573756572#64).take 7) (leBytes64 0x79656b2065736162#64) (by decide)).symm
  rw [show ((leBytes64 0x6220646573756572#64).take 7).length = 7 from rfl, heq] at happ; exact Entails.of_eq happ

theorem merge_malformed_bytes (strPtr : BitVec 64) :
    (ptsTo strPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗ ptsTo (strPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ⊢
      ptsTo strPtr .full malformedFileBytes := by
  have heq : (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64 = malformedFileBytes := rfl
  have happ := (ptsTo_append_full strPtr ((leBytes64 0x656d726f666c616d#64).take 6) (leBytes64 0x656c69662064656d#64) (by decide)).symm
  rw [show ((leBytes64 0x656d726f666c616d#64).take 6).length = 6 from rfl, heq] at happ; exact Entails.of_eq happ

theorem merge_base_keys_suffix (bkBuf : BitVec 64) (nm : List (BitVec 8)) (hbnd : bkBuf.toNat + (nm.length + 10) ≤ 2 ^ 64) :
    (ptsTo bkBuf .full nm ∗ ptsTo (bkBuf + BitVec.ofNat 64 nm.length) .full (leBytes64 0x656b2d657361622e#64) ∗
      ptsTo ((bkBuf + BitVec.ofNat 64 nm.length) + 8#64) .full (leBytes16 0x7379#16)) ⊢ ptsTo bkBuf .full (nm ++ baseKeysSuffixBytes) := by
  have hsuf : leBytes64 0x656b2d657361622e#64 ++ leBytes16 0x7379#16 = baseKeysSuffixBytes := rfl
  have ha1 := (ptsTo_append_full (bkBuf + BitVec.ofNat 64 nm.length) (leBytes64 0x656b2d657361622e#64) (leBytes16 0x7379#16) (by decide)).symm
  rw [leBytes64_len, hsuf] at ha1; sep_rw [ha1]
  have ha2 := (ptsTo_append_full bkBuf nm baseKeysSuffixBytes (by show nm.length + 10 ≤ 2 ^ 64; omega)).symm
  sep_rw [Entails.of_eq ha2]; exact Entails.rfl

theorem msub_mod37 {n : Nat} (hn : n ≤ FILE_CAP) :
    BitVec.ofNat 64 n - (BitVec.ofNat 64 n / 37#64) * 37#64 = BitVec.ofNat 64 (n % 37) := by
  have hfc : FILE_CAP = 2097152 := rfl; have hn64 : n < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  have hdiv : ((BitVec.ofNat 64 n / 37#64) * 37#64).toNat = (n / 37) * 37 := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    change ((n / 37) * 37) % 2 ^ 64 = (n / 37) * 37; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hdiv, Nat.mod_eq_of_lt (by omega)]
  · omega
  · rw [BitVec.le_def, hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact Nat.div_mul_le_self n 37

theorem hasChunk37_step_eq {rem used : List (BitVec 8)} (h37 : 37 ≤ rem.length) (heq : rem.take 37 = used) :
    hasChunk37 rem used = true := by
  cases rem with
  | nil => contradiction
  | cons b bs =>
    rw [hasChunk37]
    · simp only [show ¬ (b :: bs).length < 37 by omega, ↓reduceDIte, beq_iff_eq.mpr heq, ↓reduceIte]
    · exact List.cons_ne_nil b bs

theorem hasChunk37_step_ne {rem used : List (BitVec 8)} (h37 : 37 ≤ rem.length) (hne : rem.take 37 ≠ used) :
    hasChunk37 rem used = hasChunk37 (rem.drop 37) used := by
  cases rem with
  | nil => contradiction
  | cons b bs =>
    have hdef := hasChunk37.eq_def (b :: bs) used
    simp only [show ¬ (b :: bs).length < 37 by omega, ↓reduceDIte, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte] at hdef
    exact hdef

end LibsignalBinary.Proofs.Cli.StoresKyber3a
