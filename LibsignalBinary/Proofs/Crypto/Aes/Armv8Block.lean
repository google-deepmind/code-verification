/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.AesV5Armv8EncryptDecomp
import GeneratedLean.VDec.AesV5Armv8DecryptDecomp
import GeneratedLean.VDec.AesV5Armv8DecryptParDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# ARMv8 Hardware AES-256 Block Operations (`LibsignalBinary.Proofs.Crypto.Aes.Armv8Block`)

Layout-generic `AbiCallOk` contracts for `encrypt::<15>`, `decrypt::<15>`,
`decrypt_par::<15, U17>` (disjoint and in-place), and FIPS 197 corollaries,
proved via ProofLib V5 Tier-1 `BufReaches` (`arm64BufRawSem`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8Block

open Arm64 (evalAesOp)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded ptsTo ptsToU128 Entails emp
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  evalAesOp_aesd_comm armv8ExpandKey armv8InvExpandedKeys armv8Encrypt15 armv8Decrypt15
  armv8DecryptPar17 roundKeys15At blocks17At
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  armv8Encrypt15_bytesToKey32 armv8Decrypt15_bytesToKey32 armv8DecryptPar17_bytesToKey32
)
open ProofLib.V4 (Val)
open ProofLib.Core.V5 (
  BufCell BufMem BufReaches Mem2RegPlan checkMem2Reg_empty promoteFn initRegs updateBytes
  val_decodeLE_leBytes128
)
open ProofLib.Arm64.V5 (
  arm64BufRawSem bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_gpr aapcs64GprVals
  interpBufMem_arm64_init interpBufMem_arm64_nil
)
open GeneratedLean.VDec.AesV5Armv8EncryptDecomp (aesArmv8Encrypt_hints aesArmv8Encrypt_l2 aesArmv8Encrypt_lowerSound)
open GeneratedLean.VDec.AesV5Armv8DecryptDecomp (aesArmv8Decrypt_hints aesArmv8Decrypt_l2 aesArmv8Decrypt_lowerSound)
open GeneratedLean.VDec.AesV5Armv8DecryptParDecomp (aesArmv8DecryptPar_hints aesArmv8DecryptPar_l2 aesArmv8DecryptPar_lowerSound)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::encdec::encrypt::<15>` code atom. -/
abbrev armv8Encrypt15Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt::<15>` code atom. -/
abbrev armv8Decrypt15Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt_par::<15, U17>` code atom. -/
abbrev armv8DecryptPar17Atom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom

/-! ## 0. `u128` Array Layout & Tier-1 `BufCell` Helpers -/

private def u128ListBytes (xs : List (BitVec 128)) : List (BitVec 8) :=
  (xs.map AsmCore.leBytes128).flatten

private theorem u128ListBytes_length (xs : List (BitVec 128)) :
    (u128ListBytes xs).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [u128ListBytes, List.map_cons, List.flatten_cons, List.length_append,
        AtomSep.length_leBytes128, List.length_cons] at ih ⊢; omega

private theorem u128ListBytes_drop_take (xs : List (BitVec 128)) (i : Nat) (hi : i < xs.length) :
    ((u128ListBytes xs).drop (16 * i)).take 16 = AsmCore.leBytes128 xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases i with
      | zero =>
          simp only [Nat.mul_zero, List.drop_zero, u128ListBytes, List.map_cons, List.flatten_cons,
            List.getElem_cons_zero]
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      | succ k =>
          simp only [u128ListBytes, List.map_cons, List.flatten_cons, List.getElem_cons_succ]
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [AtomSep.length_leBytes128]; omega),
            List.nil_append, AtomSep.length_leBytes128, show 16 * (k + 1) - 16 = 16 * k by omega]
          exact ih k (by simpa using hi)

private theorem u128ListBytes_updateBytes (xs : List (BitVec 128)) (i : Nat) (v : BitVec 128)
    (hi : i < xs.length) :
    updateBytes (u128ListBytes xs) (16 * i) (AsmCore.leBytes128 v) = u128ListBytes (xs.set i v) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases i with
      | zero =>
          simp only [Nat.mul_zero, updateBytes, List.take_zero, List.nil_append,
            AtomSep.length_leBytes128, Nat.zero_add, u128ListBytes, List.map_cons,
            List.flatten_cons, List.set_cons_zero, List.drop_append]
          simp
      | succ k =>
          simp only [updateBytes, AtomSep.length_leBytes128, u128ListBytes, List.map_cons,
            List.flatten_cons, List.set_cons_succ] at ih ⊢
          rw [List.take_append, List.take_of_length_le (by rw [AtomSep.length_leBytes128]; omega),
            List.drop_append, List.drop_eq_nil_of_le (by rw [AtomSep.length_leBytes128]; omega),
            List.nil_append, AtomSep.length_leBytes128,
            show 16 * (k + 1) - 16 = 16 * k by omega,
            show 16 * (k + 1) + 16 - 16 = 16 * k + 16 by omega,
            ← ih k (by simpa using hi)]
          simp only [List.append_assoc]

private theorem ptsTo_u128ListBytes_cons (ptr : BitVec 64) (dq : Dfrac) (x : BitVec 128)
    (xs : List (BitVec 128)) (hBnd : 16 + 16 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr dq (u128ListBytes (x :: xs)) =
      (ptsToU128 ptr dq x ∗ ptsTo (ptr + 16#64) dq (u128ListBytes xs)) := by
  change ptsTo ptr dq (AsmCore.leBytes128 x ++ u128ListBytes xs) = _
  rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, u128ListBytes_length]; exact hBnd)]
  simp only [AtomSep.length_leBytes128, ptsToU128]

private theorem vec15_toList_eq (ek : Vector (BitVec 128) 15) :
    ek.toList = [ek[0], ek[1], ek[2], ek[3], ek[4], ek[5], ek[6], ek[7],
                 ek[8], ek[9], ek[10], ek[11], ek[12], ek[13], ek[14]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
  | n + 15, h => simp at h

private theorem vec17_toList_eq (blks : Vector (BitVec 128) 17) :
    blks.toList = [blks[0], blks[1], blks[2], blks[3], blks[4], blks[5], blks[6], blks[7],
                   blks[8], blks[9], blks[10], blks[11], blks[12], blks[13], blks[14], blks[15],
                   blks[16]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
  | n + 17, h => simp at h

private theorem roundKeys15At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (ek : Vector (BitVec 128) 15) :
    roundKeys15At ptr dq ek = ptsTo ptr dq (u128ListBytes ek.toList) := by
  rw [vec15_toList_eq]
  repeat rw [ptsTo_u128ListBytes_cons _ _ _ _ (by simp)]
  simp only [u128ListBytes, List.map_nil, List.flatten_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp,
    BitVec.add_assoc]
  dsimp only [roundKeys15At]; rfl

private theorem blocks17At_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (blks : Vector (BitVec 128) 17) :
    blocks17At ptr dq blks = ptsTo ptr dq (u128ListBytes blks.toList) := by
  rw [vec17_toList_eq]
  repeat rw [ptsTo_u128ListBytes_cons _ _ _ _ (by simp)]
  simp only [u128ListBytes, List.map_nil, List.flatten_nil, AtomSep.ptsTo_nil, AtomSep.sepConj_emp,
    BitVec.add_assoc]
  dsimp only [blocks17At]; rfl

private theorem bufCell_read_u128_single (base : BitVec 64) (dq : Dfrac) (x : BitVec 128) :
    (BufCell.init base dq (AsmCore.leBytes128 x)).read base .w128 = some (.v128 x) := by
  rw [BufCell.read_init_zero base dq (AsmCore.leBytes128 x) .w128 (by simp) (by simp [ProofLib.V4.MemW.bytes])]
  rw [show (AsmCore.leBytes128 x).take ProofLib.V4.MemW.w128.bytes = AsmCore.leBytes128 x by
    exact List.take_of_length_le (by simp [ProofLib.V4.MemW.bytes])]
  rw [val_decodeLE_leBytes128]

private theorem bufCell_write_u128_single (base : BitVec 64) (old v : BitVec 128) :
    (BufCell.init base .full (AsmCore.leBytes128 old)).write base .w128 (.v128 v) =
      some [.init base .full (AsmCore.leBytes128 v)] := by
  rw [BufCell.write_init_zero base (AsmCore.leBytes128 old) .w128 (.v128 v) (by simp) (by simp [ProofLib.V4.MemW.bytes])]
  simp only [updateBytes, List.take_zero, List.nil_append, ProofLib.V4.Tactics.val_encodeLE_w128,
    AtomSep.length_leBytes128, Nat.zero_add, List.drop_eq_nil_of_le (by simp : (AsmCore.leBytes128 old).length ≤ 16),
    List.append_nil]

private theorem bufCell_read_u128List (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 128)) (i : Nat) (hi : i < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u128ListBytes xs)).read (base + BitVec.ofNat 64 (16 * i)) .w128 =
      some (.v128 xs[i]) := by
  rw [BufCell.read_init_at base dq _ (16 * i) .w128
    (by rw [u128ListBytes_length]; exact hBnd)
    (by rw [u128ListBytes_length]; simp only [ProofLib.V4.MemW.bytes]; omega)]
  change some (Val.decodeLE .w128 (((u128ListBytes xs).drop (16 * i)).take 16)) = _
  rw [u128ListBytes_drop_take xs i hi, val_decodeLE_leBytes128]

private theorem bufCell_read_u128List_0 (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 128)) (hi : 0 < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u128ListBytes xs)).read base .w128 = some (.v128 xs[0]) := by
  simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    bufCell_read_u128List base dq xs 0 hi hBnd

private theorem bitvec64_of_mod16 (off : BitVec 64) (hMod : off.toNat % 16 = 0) :
    off = BitVec.ofNat 64 (16 * (off.toNat / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bufCell_read_u128List_off (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 128)) (off : BitVec 64) (hMod : off.toNat % 16 = 0)
    (hi : off.toNat / 16 < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u128ListBytes xs)).read (base + off) .w128 =
      some (.v128 xs[off.toNat / 16]) := by
  conv_lhs => rw [bitvec64_of_mod16 off hMod]
  exact bufCell_read_u128List base dq xs (off.toNat / 16) hi hBnd

private theorem bufCell_write_u128List (base : BitVec 64)
    (xs : List (BitVec 128)) (i : Nat) (v : BitVec 128)
    (hi : i < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u128ListBytes xs)).write (base + BitVec.ofNat 64 (16 * i)) .w128 (.v128 v) =
      some [.init base .full (u128ListBytes (xs.set i v))] := by
  rw [BufCell.write_init_at base _ (16 * i) .w128 (.v128 v)
    (by rw [u128ListBytes_length]; exact hBnd)
    (by rw [u128ListBytes_length]; simp only [ProofLib.V4.MemW.bytes]; omega)]
  rw [ProofLib.V4.Tactics.val_encodeLE_w128, u128ListBytes_updateBytes xs i v hi]

private theorem bufCell_write_u128List_0 (base : BitVec 64)
    (xs : List (BitVec 128)) (v : BitVec 128)
    (hi : 0 < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u128ListBytes xs)).write base .w128 (.v128 v) =
      some [.init base .full (u128ListBytes (xs.set 0 v))] := by
  simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    bufCell_write_u128List base xs 0 v hi hBnd

private theorem bufCell_write_u128List_off (base : BitVec 64)
    (xs : List (BitVec 128)) (off : BitVec 64) (v : BitVec 128) (hMod : off.toNat % 16 = 0)
    (hi : off.toNat / 16 < xs.length) (hBnd : 16 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u128ListBytes xs)).write (base + off) .w128 (.v128 v) =
      some [.init base .full (u128ListBytes (xs.set (off.toNat / 16) v))] := by
  conv_lhs => rw [bitvec64_of_mod16 off hMod]
  exact bufCell_write_u128List base xs (off.toNat / 16) v hi hBnd

local syntax "aes_buf_read_list" : tactic
local macro_rules
  | `(tactic| aes_buf_read_list) =>
    `(tactic| (
      first
      | ((with_reducible apply bufCell_read_u128List_0) <;> (rw [Vector.length_toList]; decide +kernel))
      | ((with_reducible apply bufCell_read_u128List_off) <;> first | decide +kernel | (rw [Vector.length_toList]; decide +kernel))))

local syntax "aes_buf_write_list" : tactic
local macro_rules
  | `(tactic| aes_buf_write_list) =>
    `(tactic| (
      first
      | ((with_reducible apply bufCell_write_u128List_0) <;> ((repeat rw [List.length_set]); rw [Vector.length_toList]; decide +kernel))
      | ((with_reducible apply bufCell_write_u128List_off) <;> first | decide +kernel | ((repeat rw [List.length_set]); rw [Vector.length_toList]; decide +kernel))))

private theorem codeAtom_cpuAes_entails_veneers_noRelocs (atom : AtomSep.ObjLink.CodeAtom)
    (pl : LinkPlacement) (hrel : atom.relocs = []) :
    (CodeAtomLoaded atom pl ∗ AtomSep.cpuAes) ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl := by
  rw [← AtomSep.sepConj_emp (CodeAtomLoaded atom pl ∗ AtomSep.cpuAes)]
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs hrel)

private theorem abiCallOk_of_aes3_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom : AtomSep.ObjLink.CodeAtom} {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc}
    {fn : ProofLib.V4.V4Fn} {p0 p1 p2 : BitVec 64} {preRes postRes : SepProp}
    {m₀ m₁ : BufMem}
    (hLower : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ AtomSep.cpuAes) (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) cc 0 .sysv fn)
    (hReach : ∀ ab, BufReaches (promoteFn fn Mem2RegPlan.empty) (fun _ => 0#64) ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = m₁)
      fn.entry [.int .w64 p0, .int .w64 p1, .int .w64 p2] (initRegs Mem2RegPlan.empty) m₀ arm64BufRawSem)
    (hPre : preRes ⊢ ProofLib.Core.V5.interpBufMem ProofLib.Arm64.V4.arm64V4Arch.logic m₀ ∗ emp)
    (hPost : (ProofLib.Core.V5.interpBufMem ProofLib.Arm64.V4.arm64V4Arch.logic m₁ ∗ emp) ⊢ postRes)
    (hCc : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false := by rfl) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl ∗ AtomSep.cpuAes)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = p0 ∧ rb.x1 = p1 ∧ rb.x2 = p2⌝ ∗ preRes
        post := fun _ _ => postRes } := by
  subst hCc
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 0)
    (checkMem2Reg_empty _) rfl (Nat.le_refl 0) hLower
    (fun xs => ⌜xs = [p0, p1, p2]⌝ ∗ preRes) (fun _ _ => postRes)
    (fun rb => AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ =>
      AtomSep.pure_sepConj_intro_left (by simp only [aapcs64GprVals, hx0, hx1, hx2]) (Entails.refl _))
    (fun _ _ => Entails.refl _)
    (fun xs ab _ => AtomSep.pure_sepConj_elim_left fun hEq => by
      subst hEq
      exact bufWitness_intro (hLe := ProofLib.Core.V5.instBufRawLeRefl _) (hReach ab) hPre hPost)

/-! ## 1. `encrypt::<15>` & `decrypt::<15>` (`39` Insns Each) -/

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::encrypt::<15>`. -/
@[expose] def armv8Encrypt15DisjointSpec (ekPtr inPtr outPtr : BitVec 64)
    (dqEk dqIn : Dfrac) (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At ekPtr dqEk ek ∗ ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk ek ∗ ptsToU128 inPtr dqIn blk ∗
    ptsToU128 outPtr .full (armv8Encrypt15 ek blk)

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::encrypt::<15>`. -/
@[expose] def armv8Encrypt15InPlaceSpec (ekPtr blkPtr : BitVec 64)
    (dqEk : Dfrac) (ek : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full (armv8Encrypt15 ek blk)

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::decrypt::<15>`. -/
@[expose] def armv8Decrypt15DisjointSpec (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ ptsToU128 inPtr dqIn blk ∗
    ptsToU128 outPtr .full (armv8Decrypt15 dk blk)

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::decrypt::<15>`. -/
@[expose] def armv8Decrypt15InPlaceSpec (dkPtr blkPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full (armv8Decrypt15 dk blk)

private theorem aesArmv8Encrypt_buf_reaches
    (symAddr : ProofLib.V4.SymId → BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128)
    (inIdx : Nat) (tail : BufMem)
    (hIn : ([BufCell.init outPtr .full (AsmCore.leBytes128 oldOut),
             BufCell.init ekPtr dqEk (u128ListBytes ek.toList)] ++ tail)[inIdx]? =
           some (BufCell.init inPtr dqIn (AsmCore.leBytes128 blk))) :
    BufReaches (promoteFn aesArmv8Encrypt_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
        m' = BufCell.init outPtr .full (AsmCore.leBytes128 (armv8Encrypt15 ek blk)) ::
             BufCell.init ekPtr dqEk (u128ListBytes ek.toList) :: tail)
      aesArmv8Encrypt_l2.entry [.int .w64 ekPtr, .int .w64 inPtr, .int .w64 outPtr]
      (initRegs Mem2RegPlan.empty)
      (BufCell.init outPtr .full (AsmCore.leBytes128 oldOut) ::
       BufCell.init ekPtr dqEk (u128ListBytes ek.toList) :: tail)
      arm64BufRawSem := by
  buf_enter
  repeat
    first
    | buf_steps
    | (buf_load 1; (on_goal 1 => aes_buf_read_list))
    | (buf_load inIdx; (on_goal 1 => exact hIn); (on_goal 1 => with_reducible exact bufCell_read_u128_single _ _ _))
    | (buf_store 0; (on_goal 1 => with_reducible exact bufCell_write_u128_single _ _ _))
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [armv8Encrypt15, Fin.foldl_succ, Fin.foldl_zero, Vector.getElem_toList,
    BitVec.toNat_ofNat]
  rfl

private theorem aesArmv8Decrypt_buf_reaches
    (symAddr : ProofLib.V4.SymId → BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128)
    (inIdx : Nat) (tail : BufMem)
    (hIn : ([BufCell.init outPtr .full (AsmCore.leBytes128 oldOut),
             BufCell.init dkPtr dqDk (u128ListBytes dk.toList)] ++ tail)[inIdx]? =
           some (BufCell.init inPtr dqIn (AsmCore.leBytes128 blk))) :
    BufReaches (promoteFn aesArmv8Decrypt_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
        m' = BufCell.init outPtr .full (AsmCore.leBytes128 (armv8Decrypt15 dk blk)) ::
             BufCell.init dkPtr dqDk (u128ListBytes dk.toList) :: tail)
      aesArmv8Decrypt_l2.entry [.int .w64 dkPtr, .int .w64 inPtr, .int .w64 outPtr]
      (initRegs Mem2RegPlan.empty)
      (BufCell.init outPtr .full (AsmCore.leBytes128 oldOut) ::
       BufCell.init dkPtr dqDk (u128ListBytes dk.toList) :: tail)
      arm64BufRawSem := by
  buf_enter
  repeat
    first
    | buf_steps
    | (buf_load 1; (on_goal 1 => aes_buf_read_list))
    | (buf_load inIdx; (on_goal 1 => exact hIn); (on_goal 1 => with_reducible exact bufCell_read_u128_single _ _ _))
    | (buf_store 0; (on_goal 1 => with_reducible exact bufCell_write_u128_single _ _ _))
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp only [armv8Decrypt15, Fin.foldl_succ, Fin.foldl_zero, Vector.getElem_toList,
    BitVec.toNat_ofNat]
  rfl

private theorem cpuAes_entails_reqCpu {req : Arm64.CpuProfile}
    (h : ∀ c : Arm64.CpuProfile, c.aes = true → AtomSep.cpuProfileSupports req c = true) :
    AtomSep.cpuAes ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports req c = true) := by
  rw [AtomSep.cpuAes_eq]
  exact AtomSep.cpuProp_mono h

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_encrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl ∗ AtomSep.cpuAes)
      (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut) :=
  abiCallOk_of_aes3_buf
    (aesArmv8Encrypt_lowerSound onExit pl (CodeAtomLoaded armv8Encrypt15Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8Encrypt15Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8Encrypt_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8Encrypt_buf_reaches _ ab ekPtr inPtr outPtr dqEk dqIn ek blk oldOut 2
      [.init inPtr dqIn (AsmCore.leBytes128 blk)] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_encrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl ∗ AtomSep.cpuAes)
      (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk) :=
  abiCallOk_of_aes3_buf
    (aesArmv8Encrypt_lowerSound onExit pl (CodeAtomLoaded armv8Encrypt15Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8Encrypt15Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8Encrypt_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8Encrypt_buf_reaches _ ab ekPtr blkPtr blkPtr dqEk .full ek blk blk 0 [] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl ∗ AtomSep.cpuAes)
      (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut) :=
  abiCallOk_of_aes3_buf
    (aesArmv8Decrypt_lowerSound onExit pl (CodeAtomLoaded armv8Decrypt15Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8Decrypt15Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8Decrypt_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8Decrypt_buf_reaches _ ab dkPtr inPtr outPtr dqDk dqIn dk blk oldOut 2
      [.init inPtr dqIn (AsmCore.leBytes128 blk)] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl ∗ AtomSep.cpuAes)
      (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk) :=
  abiCallOk_of_aes3_buf
    (aesArmv8Decrypt_lowerSound onExit pl (CodeAtomLoaded armv8Decrypt15Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8Decrypt15Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8Decrypt_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8Decrypt_buf_reaches _ ab dkPtr blkPtr blkPtr dqDk .full dk blk blk 0 [] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, ptsToU128, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-! ## 2. `aes::armv8::encdec::decrypt_par::<15, U17>` (`503` Insns) -/

/-- Disjoint `inPtr` / `outPtr` AAPCS64 contract for `aes::armv8::encdec::decrypt_par::<15, U17>`. -/
@[expose] def armv8DecryptPar17DisjointSpec (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15)
    (blks oldOut : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ blocks17At outPtr .full oldOut)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗
    blocks17At outPtr .full (armv8DecryptPar17 dk blks)

/-- In-place (`inPtr = outPtr = bufPtr`) AAPCS64 contract for `decrypt_par::<15, U17>`. -/
@[expose] def armv8DecryptPar17InPlaceSpec (dkPtr bufPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full (armv8DecryptPar17 dk blks)

private theorem list_set17_par_eq (xs : List (BitVec 128)) (hLen : xs.length = 17)
    (v0 v1 v2 v3 v6 v7 v4 v5 v8 v9 v10 v11 v12 v13 v14 v15 v16 : BitVec 128) :
    ((((((((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 6 v6).set 7 v7).set
      4 v4).set 5 v5).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set
      12 v12).set 13 v13).set 14 v14).set 15 v15).set 16 v16 =
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := by
  match xs, hLen with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem decrypt15_rev (dk : Vector (BitVec 128) 15) (b : BitVec 128) :
    dk[14] ^^^ evalAesOp .AESD
      (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
        (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
          (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
            (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
              (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
                (evalAesOp .AESIMC 0#128 (evalAesOp .AESD (evalAesOp .AESIMC 0#128 (evalAesOp .AESD
                  (evalAesOp .AESIMC 0#128 (evalAesOp .AESD b dk[0])) dk[1])) dk[2])) dk[3]))
              dk[4])) dk[5])) dk[6])) dk[7])) dk[8])) dk[9])) dk[10])) dk[11])) dk[12])) dk[13] =
      armv8Decrypt15 dk b := by
  simp only [armv8Decrypt15, Fin.foldl_succ, Fin.foldl_zero,
    evalAesOp_aesd_comm _ dk[0], evalAesOp_aesd_comm _ dk[1], evalAesOp_aesd_comm _ dk[2],
    evalAesOp_aesd_comm _ dk[3], evalAesOp_aesd_comm _ dk[4], evalAesOp_aesd_comm _ dk[5],
    evalAesOp_aesd_comm _ dk[6], evalAesOp_aesd_comm _ dk[7], evalAesOp_aesd_comm _ dk[8],
    evalAesOp_aesd_comm _ dk[9], evalAesOp_aesd_comm _ dk[10], evalAesOp_aesd_comm _ dk[11],
    evalAesOp_aesd_comm _ dk[12], evalAesOp_aesd_comm _ dk[13]]; rfl

private theorem aesArmv8DecryptPar_buf_reaches
    (symAddr : ProofLib.V4.SymId → BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17)
    (inIdx : Nat) (tail : BufMem)
    (hIn : ([BufCell.init outPtr .full (u128ListBytes oldOut.toList),
             BufCell.init dkPtr dqDk (u128ListBytes dk.toList)] ++ tail)[inIdx]? =
           some (BufCell.init inPtr dqIn (u128ListBytes blks.toList))) :
    BufReaches (promoteFn aesArmv8DecryptPar_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
        m' = BufCell.init outPtr .full (u128ListBytes (armv8DecryptPar17 dk blks).toList) ::
             BufCell.init dkPtr dqDk (u128ListBytes dk.toList) :: tail)
      aesArmv8DecryptPar_l2.entry [.int .w64 dkPtr, .int .w64 inPtr, .int .w64 outPtr]
      (initRegs Mem2RegPlan.empty)
      (BufCell.init outPtr .full (u128ListBytes oldOut.toList) ::
       BufCell.init dkPtr dqDk (u128ListBytes dk.toList) :: tail)
      arm64BufRawSem := by
  repeat
    first
    | buf_enter
    | buf_steps
    | (buf_load 1; (on_goal 1 => aes_buf_read_list))
    | (buf_load inIdx; (on_goal 1 => exact hIn); (on_goal 1 => aes_buf_read_list))
    | (buf_store 0; (on_goal 1 => aes_buf_write_list))
  refine ⟨⟨_, rfl⟩, ?_⟩
  change BufCell.init outPtr .full (u128ListBytes _) :: _ = _
  refine congrArg (fun xs => BufCell.init outPtr .full (u128ListBytes xs) ::
    BufCell.init dkPtr dqDk (u128ListBytes dk.toList) :: tail) ?_
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Vector.getElem_toList]
  rw [list_set17_par_eq _ (by simp), vec17_toList_eq (armv8DecryptPar17 dk blks)]
  simp only [armv8DecryptPar17, Vector.getElem_map, decrypt15_rev]

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ AtomSep.cpuAes)
      (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut) :=
  abiCallOk_of_aes3_buf
    (aesArmv8DecryptPar_lowerSound onExit pl (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8DecryptPar17Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8DecryptPar_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8DecryptPar_buf_reaches _ ab dkPtr inPtr outPtr dqDk dqIn dk blks oldOut 2
      [.init inPtr dqIn (u128ListBytes blks.toList)] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, blocks17At_eq_ptsTo, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, blocks17At_eq_ptsTo, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ AtomSep.cpuAes)
      (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks) :=
  abiCallOk_of_aes3_buf
    (aesArmv8DecryptPar_lowerSound onExit pl (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ AtomSep.cpuAes)
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64)) (AtomSep.sepConj_elim_left _ _)
      (codeAtom_cpuAes_entails_veneers_noRelocs armv8DecryptPar17Atom pl rfl)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (cpuAes_entails_reqCpu fun c hc => by
          simp [AtomSep.cpuProfileSupports, aesArmv8DecryptPar_hints,
            Arm64.CpuProfile.pmullEnabled, Arm64.CpuProfile.sha512Enabled, Arm64.CpuProfile.lrcpc2Enabled, hc])))
    (fun ab => aesArmv8DecryptPar_buf_reaches _ ab dkPtr bufPtr bufPtr dqDk .full dk blks blks 0 [] rfl)
    (by simp only [roundKeys15At_eq_ptsTo, blocks17At_eq_ptsTo, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
    (by simp only [roundKeys15At_eq_ptsTo, blocks17At_eq_ptsTo, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)

/-! ## 3. FIPS 197 `CryptoGames.AES256` Corollaries -/

/-- FIPS 197 `aes256Enc` corollary for in-place `encrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_encrypt15_aes256Enc_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl ∗ AtomSep.cpuAes)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Enc (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  rw [← armv8Encrypt15_bytesToKey32 hkey]
  exact armv8_encrypt15_inplace_atom_ok onExit pl ekPtr blkPtr dqEk (armv8ExpandKey keyBytes) blk

/-- FIPS 197 `aes256Dec` corollary for in-place `decrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_decrypt15_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl ∗ AtomSep.cpuAes)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  rw [← armv8Decrypt15_bytesToKey32 hkey]
  exact armv8_decrypt15_inplace_atom_ok onExit pl dkPtr blkPtr dqDk
    (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blk

/-- FIPS 197 `aes256Dec` corollary for in-place 17-block `decrypt_par::<15, U17>`. -/
theorem armv8_decrypt_par17_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ AtomSep.cpuAes)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            blocks17At bufPtr .full blks)
        post := fun _ _ => roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          blocks17At bufPtr .full
            (blks.map (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes))) } := by
  rw [← armv8DecryptPar17_bytesToKey32 hkey]
  exact armv8_decrypt_par17_inplace_atom_ok onExit pl dkPtr bufPtr dqDk
    (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blks

end LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
