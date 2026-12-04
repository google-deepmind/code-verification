/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import

/-!
# Hardware ARMv8 AES-256-CBC 17-Block Iteration (`LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17`)

Proves the pure `blocks17At` / `cbcPrefixBytes` bridges, 17-division magic-multiplier arithmetic,
and the 17-block parallel (`decrypt_par`) and 1-block remainder (`decrypt`) hardware CBC loop
invariants for `signal_crypto::aes_cbc::aes_256_cbc_decrypt` (`aes256CbcDecryptAtom`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow CalleeSavedPreserved ptsTo ptsToUninit ptsToU8 ptsToU64 ptsToU128
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_mono bupd_intro bupd_frame_l bupd_frame_r bupd_trans
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add false_elim)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (Block blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  armv8ExpandKey armv8InvExpandedKeys roundKeys15At blocks17At bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Decrypt15Atom armv8DecryptPar17Atom
  armv8_decrypt15_aes256Dec_inplace_ok armv8_decrypt_par17_aes256Dec_inplace_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (sp_sub_mod16 leBytes128_eq_u128ToBytesLE
  u128ToBytesLE_length u128ToBytesLE_bytesToU128LE)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptAtom AesCbcPlacement AesCbcHwCtx
  u128ToBytesLE_eq_blockToBytesLE bytesToU128LE_eq_bytesToBlock
  cbcChainAt cbcChainAt_zero cbcChainAt_succ cbcChainAt_length
  cbcPrefixBytes cbcPrefixBytes_zero cbcPrefixBytes_length cbcPrefixBytes_step1)

/-! ## 1. Named Callee `AbiSpec` Wrappers for `decrypt::<15>` and `decrypt_par::<15, U17>` -/

/-- Named in-place `decrypt::<15>` `AbiSpec` so `sym_call` finds `FrameX16` / `FrameX30`. -/
@[expose] def aesDec15InPlaceSpec (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
    ptsToU128 blkPtr .full (aes256Dec (bytesToKey32 keyBytes) blk)

theorem aesDec15InPlaceSpec_frameX16 (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) :
    (aesDec15InPlaceSpec dkPtr blkPtr dqDk keyBytes blk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aesDec15InPlaceSpec_frameX30 (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) :
    (aesDec15InPlaceSpec dkPtr blkPtr dqDk keyBytes blk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aesDec15InPlace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      (aesDec15InPlaceSpec dkPtr blkPtr dqDk keyBytes blk) :=
  armv8_decrypt15_aes256Dec_inplace_ok onExit pl dkPtr blkPtr dqDk keyBytes hkey blk

/-- Named in-place `decrypt_par::<15, U17>` `AbiSpec` so `sym_call` finds `FrameX16` / `FrameX30`. -/
@[expose] def aesDecPar17InPlaceSpec (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
    (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
      blocks17At bufPtr .full blks)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
    blocks17At bufPtr .full (blks.map (aes256Dec (bytesToKey32 keyBytes)))

theorem aesDecPar17InPlaceSpec_frameX16 (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blks : Vector (BitVec 128) 17) :
    (aesDecPar17InPlaceSpec dkPtr bufPtr dqDk keyBytes blks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aesDecPar17InPlaceSpec_frameX30 (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (blks : Vector (BitVec 128) 17) :
    (aesDecPar17InPlaceSpec dkPtr bufPtr dqDk keyBytes blks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aesDecPar17InPlace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      (aesDecPar17InPlaceSpec dkPtr bufPtr dqDk keyBytes blks) :=
  armv8_decrypt_par17_aes256Dec_inplace_ok onExit pl dkPtr bufPtr dqDk keyBytes hkey blks

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  aesDec15InPlaceSpec_frameX16 aesDec15InPlaceSpec_frameX30
  aesDecPar17InPlaceSpec_frameX16 aesDecPar17InPlaceSpec_frameX30

attribute [local irreducible] aes256Dec

/-! ## 2. Pure Arithmetic, Pointer No-Wrap, & `blocks17At` / `cbcPrefixBytes` Bridges -/

theorem ptr_off_toNat_eq {base : BitVec 64} {off : Nat} (hbnd : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hoff : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [hoff, Nat.mod_eq_of_lt hbnd]

theorem ptr_off_len_le {base : BitVec 64} {off len total : Nat}
    (htot : base.toNat + total ≤ 2 ^ 64) (hle : off + len ≤ total) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases hlen0 : len = 0
  · subst hlen0; have := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [ptr_off_toNat_eq (by omega)]; omega

theorem sp_frame_off_le {sp : BitVec 64} {off len : Nat}
    (hsp : 4016 ≤ sp.toNat) (hle : off + len ≤ 4016) :
    ((sp - 4016#64) + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hle_bv : (4016#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by change 4016 ≤ sp.toNat; omega)
  have hsub : (sp - 4016#64).toNat = sp.toNat - 4016 := BitVec.toNat_sub_of_le hle_bv
  exact ptr_off_len_le (total := 4016) (by omega) hle

theorem align16_or8_eq_add8 {a : BitVec 64} (halign : a.toNat % 16 = 0) :
    a ||| 8#64 = a + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : a.toNat + 8 < 2 ^ 64 := by omega
  have hmod8 : 8 % 2 ^ 64 = 8 := by decide
  rw [hmod8, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_or, Nat.testBit_or]
  have hq : a.toNat = 16 * (a.toNat / 16) := by omega
  rw [hq]
  rcases i with _ | _ | _ | _ | i'
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · have hdiv : (16 * (a.toNat / 16) + 8) / 2 ^ (i' + 4) =
        (16 * (a.toNat / 16)) / 2 ^ (i' + 4) := by
      have hp : 2 ^ (i' + 4) = 16 * 2 ^ i' := by rw [Nat.pow_add, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hd1 : (16 * (a.toNat / 16) + 8) / 16 = a.toNat / 16 := by omega
      have hd2 : (16 * (a.toNat / 16)) / 16 = a.toNat / 16 := by omega
      rw [hd1, hd2]
    have h8div : (8#64 : BitVec 64).toNat / 2 ^ (i' + 4) = 0 := by
      change 8 / 2 ^ (i' + 4) = 0
      apply Nat.div_eq_of_lt
      have : 16 ≤ 2 ^ (i' + 4) := Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
    change (decide ((16 * (a.toNat / 16) / 2 ^ (i' + 4)) % 2 = 1) ||
        decide (((8#64 : BitVec 64).toNat / 2 ^ (i' + 4)) % 2 = 1)) =
      decide (((16 * (a.toNat / 16) + 8) / 2 ^ (i' + 4)) % 2 = 1)
    rw [h8div, hdiv]; simp

/-- Magic multiplier `UMULH` + `LSR #8` exact 17-division for `16 * numBlocks < 2 ^ 63`. -/
theorem div17_magic_nat {numBlocks : Nat} (hbnd : 16 * numBlocks < 2 ^ 63) :
    (((16 * numBlocks) * 0xf0f0f0f0f0f0f0f1) / 2 ^ 64) / 256 = numBlocks / 17 := by
  rw [Nat.div_div_eq_div_mul]; omega

/-- Decode 272 bytes into 17 little-endian 128-bit blocks. -/
@[expose] def bytesToBlocks17 (bs : List (BitVec 8)) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => bytesToU128LE ((bs.drop (16 * i.val)).take 16)

/-- Serialize 17 little-endian 128-bit blocks into 272 bytes. -/
@[expose] def blocks17Bytes (v : Vector (BitVec 128) 17) : List (BitVec 8) :=
  (v.toList.map u128ToBytesLE).flatten

theorem blocks17_toList_eq (v : Vector (BitVec 128) 17) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
      v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15], v[16]] :=
  List.ext_getElem (by simp) fun i hi1 _ => by
    have hi : i < 17 := by simpa using hi1
    interval_cases i <;> rfl

theorem blocks17Bytes_length (v : Vector (BitVec 128) 17) :
    (blocks17Bytes v).length = 272 := by
  simp [blocks17Bytes, blocks17_toList_eq, u128ToBytesLE_length]

theorem blocks17At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (v : Vector (BitVec 128) 17) :
    blocks17At ptr dq v = ptsTo ptr dq (blocks17Bytes v) := by
  dsimp only [blocks17Bytes, blocks17At, ptsToU128]
  rw [blocks17_toList_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    leBytes128_eq_u128ToBytesLE]
  iterate 16 rw [ptsTo_append (by simp [u128ToBytesLE_length]), u128ToBytesLE_length]
  simp only [BitVec.add_assoc]; rfl

theorem blocks17Bytes_bytesToBlocks17 {bs : List (BitVec 8)} (h : bs.length = 272) :
    blocks17Bytes (bytesToBlocks17 bs) = bs := by
  simp only [blocks17Bytes, bytesToBlocks17, blocks17_toList_eq, Vector.getElem_ofFn,
    Nat.reduceMul, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hc (k : Nat) (hk : 16 * k + 16 ≤ 272) :
      u128ToBytesLE (bytesToU128LE ((bs.drop (16 * k)).take 16)) = (bs.drop (16 * k)).take 16 :=
    u128ToBytesLE_bytesToU128LE (by simp [h]; omega)
  rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
      hc 5 (by omega), hc 6 (by omega), hc 7 (by omega), hc 8 (by omega), hc 9 (by omega),
      hc 10 (by omega), hc 11 (by omega), hc 12 (by omega), hc 13 (by omega), hc 14 (by omega),
      hc 15 (by omega), hc 16 (by omega)]
  have hsplit (n : Nat) : (bs.drop n).take 16 ++ bs.drop (n + 16) = bs.drop n := by
    rw [← List.drop_drop, List.take_append_drop]
  have hd272 : bs.drop 272 = [] := List.drop_eq_nil_of_le (by omega)
  rw [← List.append_nil ((bs.drop 256).take 16), ← hd272]
  simp only [hsplit]; rfl

theorem ptsTo_272_eq_blocks17At {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 272) :
    ptsTo ptr dq bs = blocks17At ptr dq (bytesToBlocks17 bs) := by
  rw [blocks17At_eq_ptsTo, blocks17Bytes_bytesToBlocks17 h]

theorem blocks17At_to_ptsToUninit (ptr : BitVec 64) (v : Vector (BitVec 128) 17) :
    blocks17At ptr .full v ⊢ |==> ptsToUninit ptr 272 := by
  rw [blocks17At_eq_ptsTo, ← blocks17Bytes_length v]
  exact ptsTo_uninit_of_full ptr (blocks17Bytes v)

/-- 16-block (`256`-byte) stack scratch layout for `[sp + 16 .. sp + 272)`. -/
@[expose] def blocks16UninitAt (p : BitVec 64) : SepProp :=
  ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
  ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗
  ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗
  ptsToUninit (p + 192#64) 16 ∗ ptsToUninit (p + 208#64) 16 ∗ ptsToUninit (p + 224#64) 16 ∗ ptsToUninit (p + 240#64) 16

theorem ptsToUninit_256_eq_blocks16UninitAt (p : BitVec 64) :
    ptsToUninit p 256 = blocks16UninitAt p := by
  dsimp only [blocks16UninitAt]
  rw [ptsToUninit_add (n := 16) (m := 240) (by decide), ptsToUninit_add (n := 16) (m := 224) (by decide),
      ptsToUninit_add (n := 16) (m := 208) (by decide), ptsToUninit_add (n := 16) (m := 192) (by decide),
      ptsToUninit_add (n := 16) (m := 176) (by decide), ptsToUninit_add (n := 16) (m := 160) (by decide),
      ptsToUninit_add (n := 16) (m := 144) (by decide), ptsToUninit_add (n := 16) (m := 128) (by decide),
      ptsToUninit_add (n := 16) (m := 112) (by decide), ptsToUninit_add (n := 16) (m := 96) (by decide),
      ptsToUninit_add (n := 16) (m := 80) (by decide), ptsToUninit_add (n := 16) (m := 64) (by decide),
      ptsToUninit_add (n := 16) (m := 48) (by decide), ptsToUninit_add (n := 16) (m := 32) (by decide),
      ptsToUninit_add (n := 16) (m := 16) (by decide)]
  simp only [sepConj_assoc]

/-- 16-block initialized stack layout for `[sp + 16 .. sp + 272)`. -/
@[expose] def blocks16InitAt (p : BitVec 64) (v : Vector (BitVec 128) 17) : SepProp :=
  ptsToU128 p .full v[0] ∗ ptsToU128 (p + 16#64) .full v[1] ∗ ptsToU128 (p + 32#64) .full v[2] ∗ ptsToU128 (p + 48#64) .full v[3] ∗
  ptsToU128 (p + 64#64) .full v[4] ∗ ptsToU128 (p + 80#64) .full v[5] ∗ ptsToU128 (p + 96#64) .full v[6] ∗ ptsToU128 (p + 112#64) .full v[7] ∗
  ptsToU128 (p + 128#64) .full v[8] ∗ ptsToU128 (p + 144#64) .full v[9] ∗ ptsToU128 (p + 160#64) .full v[10] ∗ ptsToU128 (p + 176#64) .full v[11] ∗
  ptsToU128 (p + 192#64) .full v[12] ∗ ptsToU128 (p + 208#64) .full v[13] ∗ ptsToU128 (p + 224#64) .full v[14] ∗ ptsToU128 (p + 240#64) .full v[15]

theorem blocks16InitAt_to_ptsToUninit (p : BitVec 64) (v : Vector (BitVec 128) 17) :
    blocks16InitAt p v ⊢ |==> ptsToUninit p 256 := by
  have h1 (q : BitVec 64) (x : BitVec 128) : ptsToU128 q .full x ⊢ |==> ptsToUninit q 16 := by
    dsimp only [ptsToU128]
    rw [leBytes128_eq_u128ToBytesLE, ← u128ToBytesLE_length x]
    exact ptsTo_uninit_of_full q (u128ToBytesLE x)
  have hpair {A B A' B' : SepProp} (ha : A ⊢ |==> A') (hb : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') := by
    refine Entails.trans (sepConj_mono ha hb)
      (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_))
    rw [bupd_trans]; exact Entails.rfl
  rw [ptsToUninit_256_eq_blocks16UninitAt]
  dsimp only [blocks16InitAt, blocks16UninitAt]
  exact hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _)
    (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _)
    (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _)
    (hpair (h1 _ _) (hpair (h1 _ _) (hpair (h1 _ _) (h1 _ _)))))))))))))))

/-- Split `ptsTo ctPtr dqCt ct` around a 272-byte chunk at `272 * k`. -/
theorem ptsTo_split_chunk272 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {k : Nat}
    (hk : 272 * (k + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct =
      (ptsTo ctPtr dqCt (ct.take (272 * k)) ∗
       ptsTo (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt ((ct.drop (272 * k)).take 272) ∗
       ptsTo (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) dqCt (ct.drop (272 * (k + 1)))) := by
  have heq1 : ct = ct.take (272 * k) ++ ct.drop (272 * k) := (List.take_append_drop _ _).symm
  have heq2 : ct.drop (272 * k) = (ct.drop (272 * k)).take 272 ++ ct.drop (272 * (k + 1)) := by
    rw [show 272 * (k + 1) = 272 * k + 272 by omega, ← List.drop_drop, List.take_append_drop]
  have hlen1 : (ct.take (272 * k)).length = 272 * k := by simp; omega
  have hlen2 : ((ct.drop (272 * k)).take 272).length = 272 := by simp; omega
  conv_lhs => rw [heq1, heq2]
  rw [ptsTo_append (by simp; omega), hlen1, ptsTo_append (by simp; omega), hlen2,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 272 * k + 272 = 272 * (k + 1) by omega]

/-- Split `ptsTo ctPtr dqCt ct` around a 16-byte block at `16 * m`. -/
theorem ptsTo_split_block16 {ctPtr : BitVec 64} {dqCt : Dfrac} {ct : List (BitVec 8)} {m : Nat}
    (hm : 16 * (m + 1) ≤ ct.length) (hbnd : ct.length < 2 ^ 63) :
    ptsTo ctPtr dqCt ct =
      (ptsTo ctPtr dqCt (ct.take (16 * m)) ∗
       ptsToU128 (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt
         (bytesToU128LE ((ct.drop (16 * m)).take 16)) ∗
       ptsTo (ctPtr + BitVec.ofNat 64 (16 * (m + 1))) dqCt (ct.drop (16 * (m + 1)))) := by
  have heq1 : ct = ct.take (16 * m) ++ ct.drop (16 * m) := (List.take_append_drop _ _).symm
  have heq2 : ct.drop (16 * m) = (ct.drop (16 * m)).take 16 ++ ct.drop (16 * (m + 1)) := by
    rw [show 16 * (m + 1) = 16 * m + 16 by omega, ← List.drop_drop, List.take_append_drop]
  have hlen1 : (ct.take (16 * m)).length = 16 * m := by simp; omega
  have hlen2 : ((ct.drop (16 * m)).take 16).length = 16 := by simp; omega
  have hu128 :
      ptsTo (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt ((ct.drop (16 * m)).take 16) =
        ptsToU128 (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt (bytesToU128LE ((ct.drop (16 * m)).take 16)) := by
    dsimp only [ptsToU128]; rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE hlen2]
  conv_lhs => rw [heq1, heq2]
  rw [ptsTo_append (by simp; omega), hlen1, ptsTo_append (by simp; omega), hlen2,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m + 16 = 16 * (m + 1) by omega, hu128]

/-- 17 XORed plaintext blocks produced by one iteration of the 17-block CBC decrypt loop. -/
@[expose] def cbcPar17PlainVec (keyBytes : List (BitVec 8)) (prev0 : BitVec 128)
    (cVec : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  let dec := aes256Dec (bytesToKey32 keyBytes)
  Vector.ofFn fun j : Fin 17 =>
    dec cVec[j.val] ^^^ (if j.val = 0 then prev0 else cVec[j.val - 1])

theorem cbcPrefixBytes_step17 (keyBytes ivBytes ct : List (BitVec 8)) {k : Nat}
    (hiv : ivBytes.length = 16) (hk : 17 * (k + 1) ≤ ct.length / 16) :
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++
        blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec) =
      cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1)) := by
  have hslice (j : Nat) (hj : j < 17) :
      (((ct.drop (272 * k)).take 272).drop (16 * j)).take 16 = (ct.drop (16 * (17 * k + j))).take 16 := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    rw [show min 16 (272 - 16 * j) = 16 by omega, show 272 * k + 16 * j = 16 * (17 * k + j) by omega]
  have hcElem (j : Nat) (hj : j < 17) :
      (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[j] =
        bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16) := by
    simp only [bytesToBlocks17, Vector.getElem_ofFn, hslice j hj]
    exact bytesToU128LE_eq_bytesToBlock (by simp; omega)
  have hprev0 :
      bytesToU128LE (cbcChainAt ivBytes ct (17 * k)) = bytesToBlock (cbcChainAt ivBytes ct (17 * k)) :=
    bytesToU128LE_eq_bytesToBlock (cbcChainAt_length hiv (by omega))
  dsimp only [blocks17Bytes, cbcPar17PlainVec]
  rw [blocks17_toList_eq]
  simp only [Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one,
    Nat.succ_ne_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, u128ToBytesLE_eq_blockToBytesLE, hprev0]
  rw [hcElem 0 (by decide), hcElem 1 (by decide), hcElem 2 (by decide), hcElem 3 (by decide),
      hcElem 4 (by decide), hcElem 5 (by decide), hcElem 6 (by decide), hcElem 7 (by decide),
      hcElem 8 (by decide), hcElem 9 (by decide), hcElem 10 (by decide), hcElem 11 (by decide),
      hcElem 12 (by decide), hcElem 13 (by decide), hcElem 14 (by decide), hcElem 15 (by decide),
      hcElem 16 (by decide)]
  iterate 15 rw [← List.append_assoc]
  have hs0 :
      cbcPrefixBytes keyBytes ivBytes ct (17 * k) ++
        blockToBytesLE
          (aes256Dec (bytesToKey32 keyBytes) (bytesToBlock ((ct.drop (16 * (17 * k + 0))).take 16)) ^^^
            bytesToBlock (cbcChainAt ivBytes ct (17 * k))) =
        cbcPrefixBytes keyBytes ivBytes ct (17 * k + 1) := by
    simpa [Nat.add_zero] using cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k) (by omega)
  rw [← List.append_assoc, hs0]
  have hs (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 17) :
      cbcPrefixBytes keyBytes ivBytes ct (17 * k + j) ++
        blockToBytesLE
          (aes256Dec (bytesToKey32 keyBytes) (bytesToBlock ((ct.drop (16 * (17 * k + j))).take 16)) ^^^
            bytesToBlock ((ct.drop (16 * (17 * k + (j - 1)))).take 16)) =
        cbcPrefixBytes keyBytes ivBytes ct (17 * k + (j + 1)) := by
    have hch : (ct.drop (16 * (17 * k + (j - 1)))).take 16 = cbcChainAt ivBytes ct (17 * k + j) := by
      rw [show 17 * k + j = (17 * k + (j - 1)) + 1 by omega, cbcChainAt_succ]
    rw [hch]; exact cbcPrefixBytes_step1 keyBytes ivBytes ct (m := 17 * k + j) (by omega)
  rw [hs 1 (by decide) (by decide), hs 2 (by decide) (by decide), hs 3 (by decide) (by decide),
      hs 4 (by decide) (by decide), hs 5 (by decide) (by decide), hs 6 (by decide) (by decide),
      hs 7 (by decide) (by decide), hs 8 (by decide) (by decide), hs 9 (by decide) (by decide),
      hs 10 (by decide) (by decide), hs 11 (by decide) (by decide), hs 12 (by decide) (by decide),
      hs 13 (by decide) (by decide), hs 14 (by decide) (by decide), hs 15 (by decide) (by decide),
      hs 16 (by decide) (by decide), show 17 * k + 17 = 17 * (k + 1) by omega]

theorem cbcPar17_last_eq_chainAt (ivBytes ct : List (BitVec 8)) (k : Nat) :
    (bytesToBlocks17 ((ct.drop (272 * k)).take 272))[16] =
      bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1))) := by
  simp only [bytesToBlocks17, Vector.getElem_ofFn, List.drop_take, List.drop_drop, List.take_take]
  rw [show min 16 (272 - 16 * 16) = 16 by decide, show 272 * k + 16 * 16 = 16 * (17 * k + 16) by omega,
      show 17 * (k + 1) = (17 * k + 16) + 1 by omega, cbcChainAt_succ]

/-! ## 3. Context Extraction & 17-Block Hardware Loop (`+0x01f0 .. +0x0344`) -/

theorem ctx_dec_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded aes256CbcDecryptAtom pl := by
  dsimp only [AesCbcHwCtx] at hc
  exact Entails.trans hc (Entails.trans (Carbon.sepConj_elim_right _ _) (Carbon.sepConj_elim_left _ _))

theorem ctx_dec15_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded armv8Decrypt15Atom pl := by
  dsimp only [AesCbcHwCtx] at hc
  exact Entails.trans hc (Entails.trans (Carbon.sepConj_elim_right _ _)
    (Entails.trans (Carbon.sepConj_elim_right _ _)
      (Entails.trans (Carbon.sepConj_elim_right _ _) (Carbon.sepConj_elim_left _ _))))

theorem ctx_par17_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded armv8DecryptPar17Atom pl := by
  dsimp only [AesCbcHwCtx] at hc
  exact Entails.trans hc (Entails.trans (Carbon.sepConj_elim_right _ _)
    (Entails.trans (Carbon.sepConj_elim_right _ _)
      (Entails.trans (Carbon.sepConj_elim_right _ _)
        (Entails.trans (Carbon.sepConj_elim_right _ _) (Carbon.sepConj_elim_left _ _)))))

theorem bind_regs3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur → Reaches onExit pc (A ∗ B ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ regsOwn rbCur ∗ F)
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur → Reaches onExit pc (regsOwn rbNext ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hsplit (h rbCur rfl)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left h

theorem reaches_apply_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B F : SepProp} {post : BitVec 64 → SepProp}
    (hb : A ⊢ |==> B) (hsplit : P ⊢ A ∗ F) (hcont : Reaches onExit pc (B ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hsplit
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left F hb) (bupd_frame_r B F)) hcont)

macro "prove_cs_preserved" : tactic => `(tactic|
  (repeat cases ‹CalleeSavedPreserved _ _›
   dsimp +zetaDelta only at *
   constructor <;> simp +zetaDelta only [*]))

private theorem ptsTo_pair128 (a : BitVec 64) (dq : Dfrac) (x y : BitVec 128) :
    ptsTo a dq (Arm64.leBytes128 x ++ Arm64.leBytes128 y) =
      (ptsTo a dq (Arm64.leBytes128 x) ∗ ptsTo (a + 16#64) dq (Arm64.leBytes128 y)) := by
  rw [ptsTo_append (by simp [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]),
      leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]

private theorem blocks16InitAt_writePairs (fp : BitVec 64) (cVec : Vector (BitVec 128) 17) :
    blocks16InitAt (fp + 16#64) cVec =
      (ptsTo (fp + 16#64) .full (Arm64.leBytes128 cVec[0]) ∗
       ptsTo (fp + 32#64) .full (Arm64.leBytes128 cVec[1] ++ Arm64.leBytes128 cVec[2]) ∗
       ptsTo (fp + 64#64) .full (Arm64.leBytes128 cVec[3] ++ Arm64.leBytes128 cVec[4]) ∗
       ptsTo (fp + 96#64) .full (Arm64.leBytes128 cVec[5] ++ Arm64.leBytes128 cVec[6]) ∗
       ptsTo (fp + 128#64) .full (Arm64.leBytes128 cVec[7] ++ Arm64.leBytes128 cVec[8]) ∗
       ptsTo (fp + 160#64) .full (Arm64.leBytes128 cVec[9] ++ Arm64.leBytes128 cVec[10]) ∗
       ptsTo (fp + 192#64) .full (Arm64.leBytes128 cVec[11] ++ Arm64.leBytes128 cVec[12]) ∗
       ptsTo (fp + 224#64) .full (Arm64.leBytes128 cVec[13] ++ Arm64.leBytes128 cVec[14]) ∗
       ptsTo (fp + 256#64) .full (Arm64.leBytes128 cVec[15])) := by
  dsimp only [blocks16InitAt, ptsToU128]; simp only [ptsTo_pair128, BitVec.add_assoc, sepConj_assoc]; rfl

private theorem blocks16InitAt_readPairs (fp : BitVec 64) (cVec : Vector (BitVec 128) 17) :
    blocks16InitAt (fp + 16#64) cVec =
      (ptsTo (fp + 16#64) .full (Arm64.leBytes128 cVec[0] ++ Arm64.leBytes128 cVec[1]) ∗
       ptsTo (fp + 48#64) .full (Arm64.leBytes128 cVec[2] ++ Arm64.leBytes128 cVec[3]) ∗
       ptsTo (fp + 80#64) .full (Arm64.leBytes128 cVec[4]) ∗
       ptsTo (fp + 96#64) .full (Arm64.leBytes128 cVec[5] ++ Arm64.leBytes128 cVec[6]) ∗
       ptsTo (fp + 128#64) .full (Arm64.leBytes128 cVec[7] ++ Arm64.leBytes128 cVec[8]) ∗
       ptsTo (fp + 160#64) .full (Arm64.leBytes128 cVec[9] ++ Arm64.leBytes128 cVec[10]) ∗
       ptsTo (fp + 192#64) .full (Arm64.leBytes128 cVec[11] ++ Arm64.leBytes128 cVec[12]) ∗
       ptsTo (fp + 224#64) .full (Arm64.leBytes128 cVec[13] ++ Arm64.leBytes128 cVec[14]) ∗
       ptsTo (fp + 256#64) .full (Arm64.leBytes128 cVec[15])) := by
  dsimp only [blocks16InitAt, ptsToU128]; simp only [ptsTo_pair128, BitVec.add_assoc, sepConj_assoc]; rfl

private theorem blocks17At_pairs1248 (fp : BitVec 64) (w : Vector (BitVec 128) 17) :
    blocks17At (fp + 1248#64) .full w =
      (ptsTo (fp + 1248#64) .full (Arm64.leBytes128 w[0] ++ Arm64.leBytes128 w[1]) ∗
       ptsTo (fp + 1280#64) .full (Arm64.leBytes128 w[2] ++ Arm64.leBytes128 w[3]) ∗
       ptsTo (fp + 1312#64) .full (Arm64.leBytes128 w[4] ++ Arm64.leBytes128 w[5]) ∗
       ptsTo (fp + 1344#64) .full (Arm64.leBytes128 w[6] ++ Arm64.leBytes128 w[7]) ∗
       ptsTo (fp + 1376#64) .full (Arm64.leBytes128 w[8] ++ Arm64.leBytes128 w[9]) ∗
       ptsTo (fp + 1408#64) .full (Arm64.leBytes128 w[10] ++ Arm64.leBytes128 w[11]) ∗
       ptsTo (fp + 1440#64) .full (Arm64.leBytes128 w[12] ++ Arm64.leBytes128 w[13]) ∗
       ptsTo (fp + 1472#64) .full (Arm64.leBytes128 w[14] ++ Arm64.leBytes128 w[15]) ∗
       ptsTo (fp + 1504#64) .full (Arm64.leBytes128 w[16])) := by
  dsimp only [blocks17At, ptsToU128]; simp only [ptsTo_pair128, BitVec.add_assoc, sepConj_assoc]; rfl

private theorem cbcPar17PlainVec_pairs1248 (fp : BitVec 64) (keyBytes : List (BitVec 8))
    (prev0 : BitVec 128) (cVec : Vector (BitVec 128) 17) :
    let dec := aes256Dec (bytesToKey32 keyBytes)
    (ptsTo (fp + 1248#64) .full (Arm64.leBytes128 (dec cVec[0] ^^^ prev0) ++ Arm64.leBytes128 (dec cVec[1] ^^^ cVec[0])) ∗
     ptsTo (fp + 1280#64) .full (Arm64.leBytes128 (dec cVec[2] ^^^ cVec[1]) ++ Arm64.leBytes128 (dec cVec[3] ^^^ cVec[2])) ∗
     ptsTo (fp + 1312#64) .full (Arm64.leBytes128 (dec cVec[4] ^^^ cVec[3]) ++ Arm64.leBytes128 (dec cVec[5] ^^^ cVec[4])) ∗
     ptsTo (fp + 1344#64) .full (Arm64.leBytes128 (dec cVec[6] ^^^ cVec[5]) ++ Arm64.leBytes128 (dec cVec[7] ^^^ cVec[6])) ∗
     ptsTo (fp + 1376#64) .full (Arm64.leBytes128 (dec cVec[8] ^^^ cVec[7]) ++ Arm64.leBytes128 (dec cVec[9] ^^^ cVec[8])) ∗
     ptsTo (fp + 1408#64) .full (Arm64.leBytes128 (dec cVec[10] ^^^ cVec[9]) ++ Arm64.leBytes128 (dec cVec[11] ^^^ cVec[10])) ∗
     ptsTo (fp + 1440#64) .full (Arm64.leBytes128 (dec cVec[12] ^^^ cVec[11]) ++ Arm64.leBytes128 (dec cVec[13] ^^^ cVec[12])) ∗
     ptsTo (fp + 1472#64) .full (Arm64.leBytes128 (dec cVec[14] ^^^ cVec[13]) ++ Arm64.leBytes128 (dec cVec[15] ^^^ cVec[14])) ∗
     ptsTo (fp + 1504#64) .full (Arm64.leBytes128 (dec cVec[16] ^^^ cVec[15]))) =
    ptsTo (fp + 1248#64) .full (blocks17Bytes (cbcPar17PlainVec keyBytes prev0 cVec)) := by
  intro dec
  rw [← blocks17At_eq_ptsTo, blocks17At_pairs1248 fp (cbcPar17PlainVec keyBytes prev0 cVec)]
  simp only [cbcPar17PlainVec, Vector.getElem_ofFn, ↓reduceIte, Nat.add_one_sub_one, Nat.succ_ne_zero]; rfl

set_option maxHeartbeats 400000 in
theorem par17Iter_partA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes : List (BitVec 8)) (k rem subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hkey : keyBytes.length = 32) (hk_len : 272 * (k + 1) ≤ ct.length)
    (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
    (rbL : MachineRegs)
    (hsp : rbL.sp = sp0 - 4016#64) (hx21 : rbL.x21 = outPtr + BitVec.ofNat 64 (272 * k))
    (hx22 : rbL.x22 = BitVec.ofNat 64 rem) (hx23 : rbL.x23 = (sp0 - 4016#64) + 1248#64)
    (hx24 : rbL.x24 = (sp0 - 4016#64) + 2928#64) (hx25 : rbL.x25 = ctPtr)
    (hx26 : rbL.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64)
    (hcont : ∀ rbM : MachineRegs,
      rbM.sp = sp0 - 4016#64 → rbM.x21 = outPtr + BitVec.ofNat 64 (272 * k) →
      rbM.x22 = BitVec.ofNat 64 rem → rbM.x23 = (sp0 - 4016#64) + 1248#64 →
      rbM.x24 = (sp0 - 4016#64) + 2928#64 → rbM.x25 = ctPtr →
      rbM.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 →
      CalleeSavedPreserved rbL rbM →
      let fp := sp0 - 4016#64
      let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
      Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x268#64)
        (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbM ∗ StackBelow fp subCap ∗
          blocks16InitAt (fp + 16#64) cVec ∗
          blocks17At (fp + 1248#64) .full (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
          blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt cVec ∗
          roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ R) post) :
    let fp := sp0 - 4016#64
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x200#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbL ∗ StackBelow fp subCap ∗
        ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
        blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt cVec ∗
        roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗ R) post := by
  intro fp cVec
  let chunkBs := (ct.drop (272 * k)).take 272
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hven254 := hpl.ven_dec_254
  have hven264 := hpl.ven_dec_264
  have hcode_par17 := ctx_par17_code hc
  have hchunk_len : chunkBs.length = 272 := by dsimp [chunkBs]; simp; omega
  have hdst_bnd : (fp + 1248#64).toNat + 272 ≤ 2 ^ 64 := sp_frame_off_le (off := 1248) (len := 272) hsp_bound (by decide)
  have hsrc_bnd : (ctPtr + BitVec.ofNat 64 (272 * k)).toNat + 272 ≤ 2 ^ 64 := ptr_off_len_le (total := ct.length) (by omega) (by omega)
  have hrbL : rbL = { rbL with
      sp := fp, x21 := outPtr + BitVec.ofNat 64 (272 * k), x22 := BitVec.ofNat 64 rem,
      x23 := fp + 1248#64, x24 := fp + 2928#64, x25 := ctPtr, x26 := (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 } := by
    cases rbL; dsimp only at hsp hx21 hx22 hx23 hx24 hx25 hx26 ⊢
    subst hsp hx21 hx22 hx23 hx24 hx25 hx26; rfl
  rw [hrbL]; clear hrbL
  generalize hbase : ctPtr + BitVec.ofNat 64 (272 * k) = base at hsrc_bnd ⊢
  have hunfold_src :
      blocks17At base dqCt cVec =
        (ptsTo base dqCt (Arm64.leBytes128 cVec[0]) ∗
         ptsTo (base + 16#64) dqCt (Arm64.leBytes128 cVec[1] ++ Arm64.leBytes128 cVec[2]) ∗
         ptsTo (base + 48#64) dqCt (Arm64.leBytes128 cVec[3] ++ Arm64.leBytes128 cVec[4]) ∗
         ptsTo (base + 80#64) dqCt (Arm64.leBytes128 cVec[5] ++ Arm64.leBytes128 cVec[6]) ∗
         ptsTo (base + 112#64) dqCt (Arm64.leBytes128 cVec[7] ++ Arm64.leBytes128 cVec[8]) ∗
         ptsTo (base + 144#64) dqCt (Arm64.leBytes128 cVec[9] ++ Arm64.leBytes128 cVec[10]) ∗
         ptsTo (base + 176#64) dqCt (Arm64.leBytes128 cVec[11] ++ Arm64.leBytes128 cVec[12]) ∗
         ptsTo (base + 208#64) dqCt (Arm64.leBytes128 cVec[13] ++ Arm64.leBytes128 cVec[14]) ∗
         ptsTo (base + 240#64) dqCt (Arm64.leBytes128 cVec[15]) ∗
         ptsTo (base + 256#64) dqCt (Arm64.leBytes128 cVec[16])) := by
    dsimp only [blocks17At, ptsToU128]; simp only [ptsTo_pair128, BitVec.add_assoc, sepConj_assoc]; rfl
  have hunfold_sp16 :
      ptsToUninit (fp + 16#64) 256 =
        (ptsToUninit (fp + 16#64) 16 ∗ ptsToUninit (fp + 32#64) 32 ∗ ptsToUninit (fp + 64#64) 32 ∗
         ptsToUninit (fp + 96#64) 32 ∗ ptsToUninit (fp + 128#64) 32 ∗ ptsToUninit (fp + 160#64) 32 ∗
         ptsToUninit (fp + 192#64) 32 ∗ ptsToUninit (fp + 224#64) 32 ∗ ptsToUninit (fp + 256#64) 16) := by
    rw [ptsToUninit_add (n := 16) (m := 240) (by decide), ptsToUninit_add (n := 32) (m := 208) (by decide),
        ptsToUninit_add (n := 32) (m := 176) (by decide), ptsToUninit_add (n := 32) (m := 144) (by decide),
        ptsToUninit_add (n := 32) (m := 112) (by decide), ptsToUninit_add (n := 32) (m := 80) (by decide),
        ptsToUninit_add (n := 32) (m := 48) (by decide), ptsToUninit_add (n := 32) (m := 16) (by decide)]
    simp only [BitVec.add_assoc, sepConj_assoc]; rfl
  rw [hunfold_sp16, hunfold_src]
  sym_steps to 0x254
  sep_rw [Entails.of_eq (hunfold_src.symm.trans (ptsTo_272_eq_blocks17At hchunk_len).symm)]
  sym_call (hmemcpy dqCt chunkBs)
  rw [ptsTo_272_eq_blocks17At (ptr := fp + 1248#64) hchunk_len, ptsTo_272_eq_blocks17At (ptr := base) hchunk_len]
  sym_steps to 0x264
  have hdecPar : AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id) ctx
      (aesDecPar17InPlaceSpec (fp + 3168#64) (fp + 1248#64) .full keyBytes cVec) :=
    AbiCallOk.mono_ctx hcode_par17
      (aesDecPar17InPlace_atom_ok onExit pl (fp + 3168#64) (fp + 1248#64) .full keyBytes hkey cVec)
  sym_call hdecPar
  refine bind_regs3 fun rbM hrbM => ?_
  sep_rw [Entails.of_eq (blocks16InitAt_writePairs fp cVec).symm]
  subst hbase
  refine Reaches.mono_pre ?_ (hcont rbM (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
    (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
    (by subst hrbM; prove_cs_preserved))
  sep_cancel

set_option maxHeartbeats 400000 in
theorem par17Iter_partB1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 ctPtr outPtr : BitVec 64)
    (ct keyBytes ivBytes : List (BitVec 8)) (k rem : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (rbM : MachineRegs)
    (hsp : rbM.sp = sp0 - 4016#64) (hx21 : rbM.x21 = outPtr + BitVec.ofNat 64 (272 * k))
    (hx22 : rbM.x22 = BitVec.ofNat 64 rem) (hx23 : rbM.x23 = (sp0 - 4016#64) + 1248#64)
    (hx24 : rbM.x24 = (sp0 - 4016#64) + 2928#64) (hx25 : rbM.x25 = ctPtr)
    (hx26 : rbM.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64)
    (hcont : ∀ rbC : MachineRegs,
      rbC.sp = sp0 - 4016#64 → rbC.x0 = outPtr + BitVec.ofNat 64 (272 * k) →
      rbC.x1 = (sp0 - 4016#64) + 1248#64 → rbC.x2 = 272#64 →
      rbC.x21 = outPtr + BitVec.ofNat 64 (272 * k) → rbC.x22 = BitVec.ofNat 64 rem →
      rbC.x23 = (sp0 - 4016#64) + 1248#64 → rbC.x24 = (sp0 - 4016#64) + 2928#64 →
      rbC.x25 = ctPtr → rbC.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 →
      CalleeSavedPreserved rbM rbC →
      let fp := sp0 - 4016#64
      let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
      let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
      let pVec := cbcPar17PlainVec keyBytes prev0 cVec
      Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x328#64)
        (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbC ∗
          blocks16InitAt (fp + 16#64) cVec ∗ ptsTo (fp + 1248#64) .full (blocks17Bytes pVec) ∗
          ptsToU128 (fp + 3888#64) .full prev0 ∗ R) post) :
    let fp := sp0 - 4016#64
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x268#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbM ∗
        blocks16InitAt (fp + 16#64) cVec ∗
        blocks17At (fp + 1248#64) .full (cVec.map (aes256Dec (bytesToKey32 keyBytes))) ∗
        ptsToU128 (fp + 3888#64) .full prev0 ∗ R) post := by
  intro fp cVec prev0
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hrbM : rbM = { rbM with
      sp := fp, x21 := outPtr + BitVec.ofNat 64 (272 * k), x22 := BitVec.ofNat 64 rem,
      x23 := fp + 1248#64, x24 := fp + 2928#64, x25 := ctPtr, x26 := (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 } := by
    cases rbM; dsimp only at hsp hx21 hx22 hx23 hx24 hx25 hx26 ⊢
    subst hsp hx21 hx22 hx23 hx24 hx25 hx26; rfl
  rw [hrbM]; clear hrbM
  let dec := aes256Dec (bytesToKey32 keyBytes)
  rw [blocks16InitAt_readPairs fp cVec, blocks17At_pairs1248 fp (cVec.map dec)]
  simp only [Vector.getElem_map]
  have hu3888 : ptsToU128 (fp + 3888#64) .full prev0 = ptsTo (fp + 3888#64) .full (Arm64.leBytes128 prev0) := rfl
  rw [hu3888]
  sym_steps to 0x328
  refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbC hrbC => ?_
  sep_rw [Entails.of_eq (cbcPar17PlainVec_pairs1248 fp keyBytes prev0 cVec)]
  sep_rw [Entails.of_eq (blocks16InitAt_readPairs fp cVec).symm]
  rw [← hu3888]
  refine Reaches.mono_pre ?_ (hcont rbC (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; rfl)
    (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC])
    (by subst hrbC; constructor <;> simp only [fp, *]))
  sep_perm

private theorem rem_ne_one_iff {rem : Nat} (hpos : 1 ≤ rem) (hlt : rem < 2 ^ 63) :
    (BitVec.ofNat 64 rem != 1#64) = decide (rem ≠ 1) := by
  by_cases h1 : rem = 1
  · subst h1; decide
  · simp only [h1, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have hto := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
    exact h1 hto

set_option maxHeartbeats 400000 in
theorem par17Iter_partB2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (k rem subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hiv : ivBytes.length = 16) (hk_blk : 17 * (k + 1) ≤ ct.length / 16)
    (hct_lt : ct.length < 2 ^ 63) (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64)
    (hrem_pos : 1 ≤ rem) (hrem_lt : rem < 2 ^ 63)
    (rbC : MachineRegs)
    (hsp : rbC.sp = sp0 - 4016#64) (hx0 : rbC.x0 = outPtr + BitVec.ofNat 64 (272 * k))
    (hx1 : rbC.x1 = (sp0 - 4016#64) + 1248#64) (hx2 : rbC.x2 = 272#64)
    (hx21 : rbC.x21 = outPtr + BitVec.ofNat 64 (272 * k)) (hx22 : rbC.x22 = BitVec.ofNat 64 rem)
    (hx24 : rbC.x24 = (sp0 - 4016#64) + 2928#64) (hx25 : rbC.x25 = ctPtr)
    (hx26 : rbC.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64)
    (hcont : ∀ rbN : MachineRegs,
      rbN.sp = sp0 - 4016#64 → rbN.x21 = outPtr + BitVec.ofNat 64 (272 * (k + 1)) →
      rbN.x22 = BitVec.ofNat 64 (rem - 1) → rbN.x24 = (sp0 - 4016#64) + 2928#64 →
      rbN.x25 = ctPtr → rbN.x26 = (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) + 128#64 →
      CalleeSavedPreserved { rbC with x21 := rbN.x21, x22 := rbN.x22, x26 := rbN.x26 } rbN →
      let fp := sp0 - 4016#64
      let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
      Reaches onExit
        (pl.atomAddr aes256CbcDecryptAtom.id + (if rem = 1 then 0x344#64 else 0x200#64))
        (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbN ∗ StackBelow fp subCap ∗
          ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
          blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt cVec ∗
          ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1))) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (ct.length - 272 * (k + 1)) ∗
          ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1)))) ∗ R) post) :
    let fp := sp0 - 4016#64
    let cVec := bytesToBlocks17 ((ct.drop (272 * k)).take 272)
    let prev0 := bytesToU128LE (cbcChainAt ivBytes ct (17 * k))
    let pVec := cbcPar17PlainVec keyBytes prev0 cVec
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x328#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbC ∗ StackBelow fp subCap ∗
        blocks16InitAt (fp + 16#64) cVec ∗ ptsTo (fp + 1248#64) .full (blocks17Bytes pVec) ∗
        blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt cVec ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) ∗
        ptsToU128 (fp + 3888#64) .full prev0 ∗ R) post := by
  intro fp cVec prev0 pVec
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hven328 := hpl.ven_dec_328
  have hsrc_bnd : (fp + 1248#64).toNat + 272 ≤ 2 ^ 64 := sp_frame_off_le (off := 1248) (len := 272) hsp_bound (by decide)
  have hdst_bnd : (outPtr + BitVec.ofNat 64 (272 * k)).toNat + 272 ≤ 2 ^ 64 := ptr_off_len_le (total := ct.length) hout_bnd (by omega)
  have hrbC : rbC = { rbC with
      sp := fp, x0 := outPtr + BitVec.ofNat 64 (272 * k), x1 := fp + 1248#64, x2 := 272#64,
      x21 := outPtr + BitVec.ofNat 64 (272 * k), x22 := BitVec.ofNat 64 rem,
      x24 := fp + 2928#64, x25 := ctPtr, x26 := (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 } := by
    cases rbC; dsimp only at hsp hx0 hx1 hx2 hx21 hx22 hx24 hx25 hx26 ⊢
    subst hsp hx0 hx1 hx2 hx21 hx22 hx24 hx25 hx26; rfl
  rw [hrbC]; clear hrbC
  generalize hbase : ctPtr + BitVec.ofNat 64 (272 * k) = base
  have hout_split :
      ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) =
        (ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) 272 ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * (k + 1))) (ct.length - 272 * (k + 1))) := by
    rw [show ct.length - 272 * k = 272 + (ct.length - 272 * (k + 1)) by omega,
        ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 272 * k + 272 = 272 * (k + 1) by omega]
  rw [hout_split]
  have hpVec_len : (blocks17Bytes pVec).length = 272 := blocks17Bytes_length pVec
  sym_call (hmemcpy .full (blocks17Bytes pVec))
  have hunfold_base : blocks17At base dqCt cVec =
      (ptsToU128 base dqCt cVec[0] ∗ ptsToU128 (base + 16#64) dqCt cVec[1] ∗ ptsToU128 (base + 32#64) dqCt cVec[2] ∗
       ptsToU128 (base + 48#64) dqCt cVec[3] ∗ ptsToU128 (base + 64#64) dqCt cVec[4] ∗ ptsToU128 (base + 80#64) dqCt cVec[5] ∗
       ptsToU128 (base + 96#64) dqCt cVec[6] ∗ ptsToU128 (base + 112#64) dqCt cVec[7] ∗ ptsToU128 (base + 128#64) dqCt cVec[8] ∗
       ptsToU128 (base + 144#64) dqCt cVec[9] ∗ ptsToU128 (base + 160#64) dqCt cVec[10] ∗ ptsToU128 (base + 176#64) dqCt cVec[11] ∗
       ptsToU128 (base + 192#64) dqCt cVec[12] ∗ ptsToU128 (base + 208#64) dqCt cVec[13] ∗ ptsToU128 (base + 224#64) dqCt cVec[14] ∗
       ptsToU128 (base + 240#64) dqCt cVec[15] ∗ ptsTo (base + 256#64) dqCt (Arm64.leBytes128 cVec[16])) := rfl
  have hu3888 : ptsToU128 (fp + 3888#64) .full prev0 = ptsTo (fp + 3888#64) .full (Arm64.leBytes128 prev0) := rfl
  rw [hunfold_base, hu3888]
  sym_steps to 0x340
  sep_rw [Entails.of_eq hunfold_base.symm]
  have hmerge_out :
      (ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (272 * k)) .full (blocks17Bytes pVec)) =
      ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * (k + 1))) := by
    have hplen : (cbcPrefixBytes keyBytes ivBytes ct (17 * k)).length = 272 * k := by
      rw [cbcPrefixBytes_length (by omega)]; omega
    rw [← cbcPrefixBytes_step17 keyBytes ivBytes ct hiv hk_blk,
        ptsTo_append (by rw [hplen, hpVec_len]; omega), hplen]
  sep_rw [Entails.of_eq hmerge_out]
  have hu1248 : ptsTo (fp + 1248#64) .full (blocks17Bytes pVec) ⊢ |==> ptsToUninit (fp + 1248#64) 272 := by
    have h := ptsTo_uninit_of_full (fp + 1248#64) (blocks17Bytes pVec); rwa [hpVec_len] at h
  refine reaches_apply_bupd (blocks16InitAt_to_ptsToUninit (fp + 16#64) cVec) (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_apply_bupd hu1248 (by sep_cancel; exact Entails.rfl) ?_
  have hc16 : ptsTo (fp + 3888#64) .full (Arm64.leBytes128 cVec[16]) =
      ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * (k + 1)))) := by
    dsimp only [ptsToU128]; rw [cbcPar17_last_eq_chainAt]
  rw [hc16]
  have hx21_eq : outPtr + BitVec.ofNat 64 (272 * k + 272) = outPtr + BitVec.ofNat 64 (272 * (k + 1)) := by
    apply congrArg (outPtr + BitVec.ofNat 64 ·); omega
  have hx22_eq : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
    conv => lhs; rw [show rem = (rem - 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ 1#64
  have hx26_eq : (ctPtr + BitVec.ofNat 64 (272 * k)) + BitVec.ofNat 64 (128 + 272) =
      (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) + 128#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (ctPtr + BitVec.ofNat 64 ·); omega
  sym_branch hbne
  · rw [rem_ne_one_iff hrem_pos hrem_lt, decide_eq_true_eq] at hbne
    subst hbase
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbN hrbN => ?_
    have h := hcont rbN (by rw [hrbN]) (by rw [hrbN]; simpa using hx21_eq) (by rw [hrbN, hx22_eq])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; simpa using hx26_eq)
      (by subst hrbN; prove_cs_preserved)
    simp only [hbne, ↓reduceIte] at h
    refine Reaches.mono_pre ?_ h; sep_cancel
  · rw [rem_ne_one_iff hrem_pos hrem_lt, decide_eq_false_iff_not] at hbne
    have hr1 : rem = 1 := Classical.not_not.mp hbne
    subst hbase
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbN hrbN => ?_
    have h := hcont rbN (by rw [hrbN]) (by rw [hrbN]; simpa using hx21_eq) (by rw [hrbN, hx22_eq])
      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN]; simpa using hx26_eq)
      (by subst hrbN; prove_cs_preserved)
    simp only [hr1, ↓reduceIte] at h
    refine Reaches.mono_pre ?_ h; sep_cancel

end LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17
