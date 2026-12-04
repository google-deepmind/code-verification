/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# ARMv8 Hardware AES-256 Block Operations (`LibsignalBinary.Proofs.Crypto.Aes.Armv8Block`)

Proves layout-generic `AbiCallOk` contracts in `GeneratedLean.ProtocolAtoms`
(`LibsignalBinary`) for:
1. `aes::armv8::encdec::encrypt::<15>` (`39` insns, both disjoint `inPtr`/`outPtr` and in-place),
2. `aes::armv8::encdec::decrypt::<15>` (`39` insns, both disjoint `inPtr`/`outPtr` and in-place),
3. `aes::armv8::encdec::decrypt_par::<15, U17>` (`503` insns, 17-block parallel hardware decrypt,
   both disjoint `inPtr`/`outPtr` and in-place),
together with FIPS 197 `CryptoGames.AES256.{aes256Enc, aes256Dec}` corollaries.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8Block

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CodeAtomLoaded regsOwn StackBelow ptsToU128 Entails
)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  evalAesOp_aesd_comm
  armv8ExpandKey armv8InvExpandedKeys armv8Encrypt15 armv8Decrypt15 armv8DecryptPar17
  roundKeys15At blocks17At
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  armv8Encrypt15_bytesToKey32 armv8Decrypt15_bytesToKey32 armv8DecryptPar17_bytesToKey32
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::encdec::encrypt::<15>` code atom. -/
abbrev armv8Encrypt15Atom : Carbon.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7encryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt::<15>` code atom. -/
abbrev armv8Decrypt15Atom : Carbon.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec7decryptKjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the monomorphized `aes::armv8::encdec::decrypt_par::<15, U17>` code atom. -/
abbrev armv8DecryptPar17Atom : Carbon.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86encdec11decrypt_parKjf_INtNtCsiLq4j3OfiVB_7typenum4uint4UIntIBT_IBT_IBT_IBT_NtBV_5UTermNtNtBX_3bit2B1ENtB1W_2B0EB29_EB29_EB1U_EECs9gJywVhUl3q_13signal_cryptoAtom

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]
  exact Reaches.pure_left h

/-! ## 1. `aes::armv8::encdec::encrypt::<15>` (`39` Insns) -/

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

theorem armv8Encrypt15DisjointSpec_frameX16 (ekPtr inPtr outPtr : BitVec 64)
    (dqEk dqIn : Dfrac) (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8Encrypt15DisjointSpec_frameX30 (ekPtr inPtr outPtr : BitVec 64)
    (dqEk dqIn : Dfrac) (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::encrypt::<15>`. -/
@[expose] def armv8Encrypt15InPlaceSpec (ekPtr blkPtr : BitVec 64)
    (dqEk : Dfrac) (ek : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk ek ∗ ptsToU128 blkPtr .full (armv8Encrypt15 ek blk)

theorem armv8Encrypt15InPlaceSpec_frameX16 (ekPtr blkPtr : BitVec 64)
    (dqEk : Dfrac) (ek : Vector (BitVec 128) 15) (blk : BitVec 128) :
    (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8Encrypt15InPlaceSpec_frameX30 (ekPtr blkPtr : BitVec 64)
    (dqEk : Dfrac) (ek : Vector (BitVec 128) 15) (blk : BitVec 128) :
    (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_encrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl)
      (armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn ek blk oldOut) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [armv8Encrypt15DisjointSpec, roundKeys15At]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  subst hx0 hx1 hx2; sym_steps; sym_ret

/-- `armv8Encrypt15Atom` satisfies `armv8Encrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_encrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (ek : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id)
      (CodeAtomLoaded armv8Encrypt15Atom pl)
      (armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk ek blk) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [armv8Encrypt15InPlaceSpec, roundKeys15At]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  have hx2' : rb.x2 = rb.x1 := hx2.trans hx1.symm
  subst hx0 hx1; sym_steps; sym_ret

/-! ## 2. `aes::armv8::encdec::decrypt::<15>` (`39` Insns) -/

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

theorem armv8Decrypt15DisjointSpec_frameX16 (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8Decrypt15DisjointSpec_frameX30 (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- In-place (`inPtr = outPtr = blkPtr`) AAPCS64 contract for `aes::armv8::encdec::decrypt::<15>`. -/
@[expose] def armv8Decrypt15InPlaceSpec (dkPtr blkPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ ptsToU128 blkPtr .full (armv8Decrypt15 dk blk)

theorem armv8Decrypt15InPlaceSpec_frameX16 (dkPtr blkPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blk : BitVec 128) :
    (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8Decrypt15InPlaceSpec_frameX30 (dkPtr blkPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blk : BitVec 128) :
    (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt15_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      (armv8Decrypt15DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blk oldOut) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [armv8Decrypt15DisjointSpec, roundKeys15At]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  subst hx0 hx1 hx2
  sym_steps
  sym_ret

/-- `armv8Decrypt15Atom` satisfies `armv8Decrypt15InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt15_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      (armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk dk blk) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [armv8Decrypt15InPlaceSpec, roundKeys15At]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  have hx2' : rb.x2 = rb.x1 := hx2.trans hx1.symm
  subst hx0 hx1
  sym_steps
  sym_ret

/-! ## 3. `aes::armv8::encdec::decrypt_par::<15, U17>` (`503` Insns) -/

private theorem par17_lane_eq0 (dk : Vector (BitVec 128) 15) (b : BitVec 128) :
    let m0 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD b dk[0])
    let m1 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m0 dk[1])
    let m2 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m1 dk[2])
    let m3 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m2 dk[3])
    let m4 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m3 dk[4])
    let m5 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m4 dk[5])
    let m6 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m5 dk[6])
    let m7 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m6 dk[7])
    let m8 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m7 dk[8])
    let m9 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m8 dk[9])
    let m10 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m9 dk[10])
    let m11 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m10 dk[11])
    let m12 := evalAesOp .AESIMC 0#128 (evalAesOp .AESD m11 dk[12])
    dk[14] ^^^ evalAesOp .AESD m12 dk[13] = armv8Decrypt15 dk b := by
  dsimp only; simp only [evalAesOp_aesd_comm _ dk[0], evalAesOp_aesd_comm _ dk[1],
    evalAesOp_aesd_comm _ dk[2], evalAesOp_aesd_comm _ dk[3], evalAesOp_aesd_comm _ dk[4],
    evalAesOp_aesd_comm _ dk[5], evalAesOp_aesd_comm _ dk[6], evalAesOp_aesd_comm _ dk[7],
    evalAesOp_aesd_comm _ dk[8], evalAesOp_aesd_comm _ dk[9], evalAesOp_aesd_comm _ dk[10],
    evalAesOp_aesd_comm _ dk[11], evalAesOp_aesd_comm _ dk[12], evalAesOp_aesd_comm _ dk[13]]; rfl

private theorem armv8DecryptPar17_getElem_raw (dk : Vector (BitVec 128) 15)
    (blks : Vector (BitVec 128) 17) (i : Nat) (hi : i < 17) :
    (armv8DecryptPar17 dk blks)[i] = armv8Decrypt15 dk blks[i] := by
  unfold armv8DecryptPar17; rw [Vector.getElem_map]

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

theorem armv8DecryptPar17DisjointSpec_frameX16 (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17) :
    (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8DecryptPar17DisjointSpec_frameX30 (dkPtr inPtr outPtr : BitVec 64)
    (dqDk dqIn : Dfrac) (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17) :
    (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- In-place (`inPtr = outPtr = bufPtr`) AAPCS64 contract for `decrypt_par::<15, U17>`. -/
@[expose] def armv8DecryptPar17InPlaceSpec (dkPtr bufPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
    (roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks)
  post := fun _ _ =>
    roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full (armv8DecryptPar17 dk blks)

theorem armv8DecryptPar17InPlaceSpec_frameX16 (dkPtr bufPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem armv8DecryptPar17InPlaceSpec_frameX30 (dkPtr bufPtr : BitVec 64)
    (dqDk : Dfrac) (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def parRound1 (rk b : BitVec 128) : BitVec 128 :=
  evalAesOp .AESIMC 0#128 (evalAesOp .AESD b rk)

private def parRound1Vec (rk : BitVec 128) (s : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => parRound1 rk s[i.val]

private def parRound2 (rk0 rk1 : BitVec 128) (s : Vector (BitVec 128) 17) : Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => parRound1 rk1 (parRound1 rk0 s[i.val])

private theorem parRound2_eq_comp (rk0 rk1 : BitVec 128) (s : Vector (BitVec 128) 17) :
    parRound1Vec rk1 (parRound1Vec rk0 s) = parRound2 rk0 rk1 s := by
  apply Vector.ext; intro i hi; simp only [parRound1Vec, parRound2, Vector.getElem_ofFn]

private def parFinal3 (rk12 rk13 rk14 : BitVec 128) (s : Vector (BitVec 128) 17) :
    Vector (BitVec 128) 17 :=
  Vector.ofFn fun i : Fin 17 => rk14 ^^^ evalAesOp .AESD (parRound1 rk12 s[i.val]) rk13

private theorem parFinal3_chain_eq (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    parFinal3 dk[12] dk[13] dk[14]
      (parRound2 dk[10] dk[11] (parRound2 dk[8] dk[9] (parRound2 dk[6] dk[7]
        (parRound2 dk[4] dk[5] (parRound2 dk[2] dk[3] (parRound2 dk[0] dk[1] blks)))))) =
    armv8DecryptPar17 dk blks := by
  apply Vector.ext; intro i hi
  simp only [parFinal3, parRound2, parRound1, Vector.getElem_ofFn]
  exact (par17_lane_eq0 dk blks[i]).trans (armv8DecryptPar17_getElem_raw dk blks i hi).symm

private structure Par17Lanes (rb0 : MachineRegs) (dkPtr outPtr : BitVec 64)
    (s : Vector (BitVec 128) 17) (rb : MachineRegs) : Prop where
  (cs : Carbon.CalleeSavedPreserved rb0 rb) (x30 : rb.x30 = rb0.x30)
  (x0 : rb.x0 = dkPtr) (x2 : rb.x2 = outPtr)
  (l0 : rb.simd.v2 = s[0]) (l1 : rb.simd.v1 = s[1]) (l2 : rb.simd.v0 = s[2])
  (l3 : rb.simd.v24 = s[3]) (l4 : rb.simd.v23 = s[4]) (l5 : rb.simd.v20 = s[5])
  (l6 : rb.simd.v21 = s[6]) (l7 : rb.simd.v22 = s[7]) (l8 : rb.simd.v19 = s[8])
  (l9 : rb.simd.v18 = s[9]) (l10 : rb.simd.v17 = s[10]) (l11 : rb.simd.v16 = s[11])
  (l12 : rb.simd.v7 = s[12]) (l13 : rb.simd.v6 = s[13]) (l14 : rb.simd.v3 = s[14])
  (l15 : rb.simd.v4 = s[15]) (l16 : rb.simd.v5 = s[16])

private theorem par17_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

private theorem par17_cs_trans {a b c : MachineRegs}
    (h1 : Carbon.CalleeSavedPreserved a b) (h2 : Carbon.CalleeSavedPreserved b c) :
    Carbon.CalleeSavedPreserved a c := by
  cases h1; cases h2; constructor <;> simp [*]

private theorem par17Lanes_eta {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} (h : Par17Lanes rb0 dkPtr outPtr s rb) :
    rb =
      { rb with
        x0 := dkPtr
        x2 := outPtr
        x30 := rb0.x30
        simd :=
          { rb.simd with
            v2 := s[0], v1 := s[1], v0 := s[2], v24 := s[3], v23 := s[4],
            v20 := s[5], v21 := s[6], v22 := s[7], v19 := s[8], v18 := s[9],
            v17 := s[10], v16 := s[11], v7 := s[12], v6 := s[13], v3 := s[14],
            v4 := s[15], v5 := s[16] } } := by
  rcases h with ⟨_, hx30, hx0, hx2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, ps, fpsr, simd⟩
  cases simd
  dsimp only at hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  subst hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rfl

set_option maxHeartbeats 400000 in
private theorem par17_seg0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr inPtr outPtr : BitVec 64} {dqDk dqIn : Dfrac}
    {dk : Vector (BitVec 128) 15} {blks : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hx0 : rb0.x0 = dkPtr) (hx1 : rb0.x1 = inPtr) (hx2 : rb0.x2 = outPtr)
    (hcont : ∀ rb1 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[0] dk[1] blks) rb1 →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x138#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
          roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗ R) post := by
  have hrb0 : rb0 = { rb0 with x0 := dkPtr, x1 := inPtr, x2 := outPtr } := by
    cases rb0; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
  rw [hrb0]
  dsimp only [roundKeys15At, blocks17At]
  sym_steps to 0x138
  refine par17_bind_regs fun rb1 hrb1 => ?_
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[0] dk[1] blks) rb1 := by
    rw [hrb1]; rw [hrb0]
    refine ⟨by constructor <;> rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb1 hlanes)
  dsimp only [roundKeys15At, blocks17At]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb1 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb1)
    (hcont : ∀ rb2 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[2] dk[3] s) rb2 →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x24c#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb2 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x138#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta hl
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x24c
  refine par17_bind_regs fun rb2 hrb2 => ?_
  have hcs2 : Carbon.CalleeSavedPreserved rb1 rb2 := by
    rw [hrb2, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[2] dk[3] s) rb2 := by
    refine ⟨par17_cs_trans hl.cs hcs2, by rw [hrb2], by rw [hrb2], by rw [hrb2],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb2]; simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb2 hlanes)
  dsimp only [roundKeys15At]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb2 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb2)
    (hcont : ∀ rb3 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[4] dk[5] s) rb3 →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x360#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb3 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x24c#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb2 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta hl
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x360
  refine par17_bind_regs fun rb3 hrb3 => ?_
  have hcs3 : Carbon.CalleeSavedPreserved rb2 rb3 := by
    rw [hrb3, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[4] dk[5] s) rb3 := by
    refine ⟨par17_cs_trans hl.cs hcs3, by rw [hrb3], by rw [hrb3], by rw [hrb3],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb3]; simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb3 hlanes)
  dsimp only [roundKeys15At]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb3 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb3)
    (hcont : ∀ rb4 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[6] dk[7] s) rb4 →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x474#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb4 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x360#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb3 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta hl
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x474
  refine par17_bind_regs fun rb4 hrb4 => ?_
  have hcs4 : Carbon.CalleeSavedPreserved rb3 rb4 := by
    rw [hrb4, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[6] dk[7] s) rb4 := by
    refine ⟨par17_cs_trans hl.cs hcs4, by rw [hrb4], by rw [hrb4], by rw [hrb4],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb4]; simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb4 hlanes)
  dsimp only [roundKeys15At]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb4 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb4)
    (hcont : ∀ rb5 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[8] dk[9] s) rb5 →
      rb5.simd.v27 = dk[10] → rb5.simd.v26 = dk[11] →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x58c#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x474#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb4 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta hl
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x58c
  refine par17_bind_regs fun rb5 hrb5 => ?_
  have hcs5 : Carbon.CalleeSavedPreserved rb4 rb5 := by
    rw [hrb5, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound2 dk[8] dk[9] s) rb5 := by
    refine ⟨par17_cs_trans hl.cs hcs5, by rw [hrb5], by rw [hrb5], by rw [hrb5],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb5]; simp [parRound2, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb5 hlanes (by rw [hrb5]) (by rw [hrb5]))
  dsimp only [roundKeys15At]
  sep_perm

private theorem par17Lanes_eta_v27_v26 {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} {k27 k26 : BitVec 128}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb) (hv27 : rb.simd.v27 = k27) (hv26 : rb.simd.v26 = k26) :
    rb =
      { rb with
        x0 := dkPtr, x2 := outPtr, x30 := rb0.x30,
        simd :=
          { rb.simd with
            v2 := s[0], v1 := s[1], v0 := s[2], v24 := s[3], v23 := s[4], v20 := s[5],
            v21 := s[6], v22 := s[7], v19 := s[8], v18 := s[9], v17 := s[10], v16 := s[11],
            v7 := s[12], v6 := s[13], v3 := s[14], v4 := s[15], v5 := s[16],
            v27 := k27, v26 := k26 } } := by
  rcases hl with ⟨_, hx30, hx0, hx2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, ps, fpsr, simd⟩
  cases simd
  dsimp only at hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hv27 hv26 ⊢
  subst hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hv27 hv26
  rfl

private theorem par17Lanes_eta_v27 {rb0 rb : MachineRegs} {dkPtr outPtr : BitVec 64}
    {s : Vector (BitVec 128) 17} {k27 : BitVec 128}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb) (hv27 : rb.simd.v27 = k27) :
    rb =
      { rb with
        x0 := dkPtr, x2 := outPtr, x30 := rb0.x30,
        simd :=
          { rb.simd with
            v2 := s[0], v1 := s[1], v0 := s[2], v24 := s[3], v23 := s[4], v20 := s[5],
            v21 := s[6], v22 := s[7], v19 := s[8], v18 := s[9], v17 := s[10], v16 := s[11],
            v7 := s[12], v6 := s[13], v3 := s[14], v4 := s[15], v5 := s[16], v27 := k27 } } := by
  rcases hl with ⟨_, hx30, hx0, hx2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, ps, fpsr, simd⟩
  cases simd
  dsimp only at hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hv27 ⊢
  subst hx30 hx0 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hv27
  rfl

private def par17Mid720 (rb : MachineRegs) (dkPtr outPtr x30 : BitVec 64)
    (dk : Vector (BitVec 128) 15) (s : Vector (BitVec 128) 17) : MachineRegs :=
  { rb with
    x0 := dkPtr, x2 := outPtr, x30 := x30,
    simd :=
      { rb.simd with
        v2 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[0]) dk[13],
        v1 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[1]) dk[13],
        v0 := dk[14] ^^^ evalAesOp .AESD (parRound1 dk[12] s[2]) dk[13],
        v24 := evalAesOp .AESD (parRound1 dk[12] s[3]) dk[13],
        v23 := parRound1 dk[12] s[4], v20 := parRound1 dk[12] s[5],
        v21 := evalAesOp .AESD (parRound1 dk[12] s[6]) dk[13],
        v22 := evalAesOp .AESD (parRound1 dk[12] s[7]) dk[13],
        v19 := parRound1 dk[12] s[8], v18 := parRound1 dk[12] s[9],
        v17 := parRound1 dk[12] s[10],
        v16 := s[11], v7 := s[12], v6 := s[13], v3 := s[14], v4 := s[15], v5 := s[16],
        v25 := dk[12], v26 := dk[13], v27 := dk[14] } }

set_option maxHeartbeats 400000 in
private theorem par17_seg5a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb5 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb5)
    (hv27 : rb5.simd.v27 = dk[10]) (hv26 : rb5.simd.v26 = dk[11])
    (hcont : ∀ rb5m : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[10] s) rb5m →
      rb5m.simd.v27 = dk[14] → rb5m.simd.v26 = dk[11] →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x618#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5m ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x58c#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta_v27_v26 hl hv27 hv26
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x618
  refine par17_bind_regs fun rb5m hrb5m => ?_
  have hcs : Carbon.CalleeSavedPreserved rb5 rb5m := by rw [hrb5m, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[10] s) rb5m := by
    refine ⟨par17_cs_trans hl.cs hcs, by rw [hrb5m], by rw [hrb5m], by rw [hrb5m],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb5m]; simp [parRound1Vec, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb5m hlanes (by rw [hrb5m]) (by rw [hrb5m]))
  dsimp only [roundKeys15At]; sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg5b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb5m : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb5m)
    (hv27 : rb5m.simd.v27 = dk[14]) (hv26 : rb5m.simd.v26 = dk[11])
    (hcont : ∀ rb6 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[11] s) rb6 →
      rb6.simd.v27 = dk[14] →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x6a0#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x618#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5m ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta_v27_v26 hl hv27 hv26
  rw [heta]
  sym_steps to 0x6a0
  refine par17_bind_regs fun rb6 hrb6 => ?_
  have hcs : Carbon.CalleeSavedPreserved rb5m rb6 := by rw [hrb6, heta]; constructor <;> rfl
  have hlanes : Par17Lanes rb0 dkPtr outPtr (parRound1Vec dk[11] s) rb6 := by
    refine ⟨par17_cs_trans hl.cs hcs, by rw [hrb6], by rw [hrb6], by rw [hrb6],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [hrb6]; simp [parRound1Vec, parRound1]
  refine Reaches.mono_pre ?_ (hcont rb6 hlanes (by rw [hrb6]))
  sep_perm

private theorem par17_seg5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb5 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb5)
    (hv27 : rb5.simd.v27 = dk[10]) (hv26 : rb5.simd.v26 = dk[11])
    (hcont : ∀ rb6 : MachineRegs,
      Par17Lanes rb0 dkPtr outPtr (parRound2 dk[10] dk[11] s) rb6 →
      rb6.simd.v27 = dk[14] →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x6a0#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x58c#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb5 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  refine par17_seg5a hl hv27 hv26 fun rb5m hl5m hv27m hv26m => ?_
  refine par17_seg5b hl5m hv27m hv26m fun rb6 hl6 hv27_6 => ?_
  rw [parRound2_eq_comp] at hl6
  exact hcont rb6 hl6 hv27_6

set_option maxHeartbeats 400000 in
private theorem par17_seg6a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s : Vector (BitVec 128) 17}
    {R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 rb6 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb6)
    (hv27 : rb6.simd.v27 = dk[14])
    (hcont : ∀ rb6m : MachineRegs,
      rb6m = par17Mid720 rb6 dkPtr outPtr rb0.x30 dk s →
      Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x720#64)
        (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6m ∗
          roundKeys15At dkPtr dqDk dk ∗ R) post) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x6a0#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗ R) post := by
  have heta := par17Lanes_eta_v27 hl hv27
  rw [heta]
  dsimp only [roundKeys15At]
  sym_steps to 0x720
  refine par17_bind_regs fun rb6m hrb6m => ?_
  have hmid : rb6m = par17Mid720 rb6 dkPtr outPtr rb0.x30 dk s := hrb6m
  refine Reaches.mono_pre ?_ (hcont rb6m hmid)
  dsimp only [roundKeys15At]; sep_perm

set_option maxHeartbeats 400000 in
private theorem par17_seg6b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s oldOut : Vector (BitVec 128) 17}
    {Extra : SepProp} {rb0 rb6 rb6m : MachineRegs}
    (hl : Par17Lanes rb0 dkPtr outPtr s rb6)
    (hmid : rb6m = par17Mid720 rb6 dkPtr outPtr rb0.x30 dk s) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x720#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6m ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ Extra)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          (roundKeys15At dkPtr dqDk dk ∗ Extra ∗
           blocks17At outPtr .full (parFinal3 dk[12] dk[13] dk[14] s))) := by
  have _hcs := hl.cs
  rw [hmid]
  dsimp only [par17Mid720, blocks17At]
  simp only [parFinal3, parRound1, Vector.getElem_ofFn]
  sym_steps
  sym_ret

private theorem par17_seg6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dkPtr outPtr : BitVec 64} {dqDk : Dfrac}
    {dk : Vector (BitVec 128) 15} {s oldOut : Vector (BitVec 128) 17}
    {Extra : SepProp}
    {rb0 rb6 : MachineRegs} (hl : Par17Lanes rb0 dkPtr outPtr s rb6)
    (hv27 : rb6.simd.v27 = dk[14]) :
    Reaches onExit (pl.atomAddr armv8DecryptPar17Atom.id + 0x6a0#64)
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ Extra)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          (roundKeys15At dkPtr dqDk dk ∗ Extra ∗
           blocks17At outPtr .full (parFinal3 dk[12] dk[13] dk[14] s))) := by
  have hpre :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ Extra) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0 ∗ Extra)) := by sep_perm
  rw [hpre]
  refine par17_seg6a hl hv27 fun rb6m hmid => ?_
  have hmid' :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6m ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0 ∗ Extra)) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6m ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ Extra) := by sep_perm
  rw [hmid']
  exact par17_seg6b hl hmid

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17DisjointSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_disjoint_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr inPtr outPtr : BitVec 64) (dqDk dqIn : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks oldOut : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      (armv8DecryptPar17DisjointSpec dkPtr inPtr outPtr dqDk dqIn dk blks oldOut) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [armv8DecryptPar17DisjointSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  rw [← parFinal3_chain_eq dk blks]
  have hpre :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗
         blocks17At outPtr .full oldOut)) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0)) := by sep_perm
  rw [hpre]
  refine par17_seg0 rb0 hx0 hx1 hx2 fun rb1 hl1 => ?_
  have h1 :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At inPtr dqIn blks ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0)) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb1 ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0 ∗ blocks17At inPtr dqIn blks)) := by
    sep_perm
  rw [h1]
  refine par17_seg1 hl1 fun rb2 hl2 => ?_
  refine par17_seg2 hl2 fun rb3 hl3 => ?_
  refine par17_seg3 hl3 fun rb4 hl4 => ?_
  refine par17_seg4 hl4 fun rb5 hl5 hv27_5 hv26_5 => ?_
  refine par17_seg5 hl5 hv27_5 hv26_5 fun rb6 hl6 hv27_6 => ?_
  have h6 :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At outPtr .full oldOut ∗ StackBelow rb0.sp 0 ∗ blocks17At inPtr dqIn blks)) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At outPtr .full oldOut ∗
        StackBelow rb0.sp 0 ∗ blocks17At inPtr dqIn blks) := by sep_perm
  rw [h6]
  refine Reaches.mono_post ?_ (par17_seg6 hl6 hv27_6)
  intro pc'
  refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
  sep_perm

/-- `armv8DecryptPar17Atom` satisfies `armv8DecryptPar17InPlaceSpec` (`0-sorry`). -/
theorem armv8_decrypt_par17_inplace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (dk : Vector (BitVec 128) 15) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      (armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk dk blks) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [armv8DecryptPar17InPlaceSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  rw [← parFinal3_chain_eq dk blks]
  have hpre :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks)) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb0 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks ∗
        (StackBelow rb0.sp 0 ∗ Carbon.emp)) := by sep_perm
  rw [hpre]
  refine par17_seg0 rb0 hx0 hx1 hx2 fun rb1 hl1 => ?_
  refine par17_seg1 hl1 fun rb2 hl2 => ?_
  refine par17_seg2 hl2 fun rb3 hl3 => ?_
  refine par17_seg3 hl3 fun rb4 hl4 => ?_
  refine par17_seg4 hl4 fun rb5 hl5 hv27_5 hv26_5 => ?_
  refine par17_seg5 hl5 hv27_5 hv26_5 fun rb6 hl6 hv27_6 => ?_
  have h6 :
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗
        (blocks17At bufPtr .full blks ∗ (StackBelow rb0.sp 0 ∗ Carbon.emp))) =
      (CodeAtomLoaded armv8DecryptPar17Atom pl ∗ regsOwn rb6 ∗
        roundKeys15At dkPtr dqDk dk ∗ blocks17At bufPtr .full blks ∗
        StackBelow rb0.sp 0 ∗ Carbon.emp) := by sep_perm
  rw [h6]
  refine Reaches.mono_post ?_ (par17_seg6 hl6 hv27_6)
  intro pc'
  refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
  sep_perm

/-! ## 4. FIPS 197 `CryptoGames.AES256` Corollaries -/

/-- FIPS 197 `aes256Enc` corollary for in-place `encrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_encrypt15_aes256Enc_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) (CodeAtomLoaded armv8Encrypt15Atom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
        post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Enc (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  refine AbiCallOk.conseq (spec := armv8Encrypt15InPlaceSpec ekPtr blkPtr dqEk
      (armv8ExpandKey keyBytes) blk) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (armv8_encrypt15_inplace_atom_ok onExit pl ekPtr blkPtr dqEk (armv8ExpandKey keyBytes) blk)
  dsimp only [armv8Encrypt15InPlaceSpec]; rw [armv8Encrypt15_bytesToKey32 hkey]; exact Entails.rfl

/-- FIPS 197 `aes256Enc` corollary for disjoint `encrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_encrypt15_aes256Enc_disjoint_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ekPtr inPtr outPtr : BitVec 64) (dqEk dqIn : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk oldOut : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) (CodeAtomLoaded armv8Encrypt15Atom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = ekPtr ∧ rb.x1 = inPtr ∧ rb.x2 = outPtr⌝ ∗
          (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
            ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full oldOut)
        post := fun _ _ => roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
          ptsToU128 inPtr dqIn blk ∗ ptsToU128 outPtr .full
            (CryptoGames.AES256.aes256Enc (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  refine AbiCallOk.conseq (spec := armv8Encrypt15DisjointSpec ekPtr inPtr outPtr dqEk dqIn
      (armv8ExpandKey keyBytes) blk oldOut) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (armv8_encrypt15_disjoint_atom_ok onExit pl ekPtr inPtr outPtr dqEk dqIn
      (armv8ExpandKey keyBytes) blk oldOut)
  dsimp only [armv8Encrypt15DisjointSpec]; rw [armv8Encrypt15_bytesToKey32 hkey]; exact Entails.rfl

/-- FIPS 197 `aes256Dec` corollary for in-place `decrypt::<15>` (`keyBytes.length = 32`). -/
theorem armv8_decrypt15_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr blkPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blk : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id)
      (CodeAtomLoaded armv8Decrypt15Atom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = dkPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            ptsToU128 blkPtr .full blk)
        post := fun _ _ =>
          roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsToU128 blkPtr .full
            (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes) blk) } := by
  refine AbiCallOk.conseq
    (spec := armv8Decrypt15InPlaceSpec dkPtr blkPtr dqDk
      (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blk)
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (armv8_decrypt15_inplace_atom_ok onExit pl dkPtr blkPtr dqDk
      (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blk)
  dsimp only [armv8Decrypt15InPlaceSpec]
  rw [armv8Decrypt15_bytesToKey32 hkey]; exact Entails.rfl

/-- FIPS 197 `aes256Dec` corollary for in-place 17-block `decrypt_par::<15, U17>`. -/
theorem armv8_decrypt_par17_aes256Dec_inplace_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dkPtr bufPtr : BitVec 64) (dqDk : Dfrac)
    (keyBytes : List (BitVec 8)) (hkey : keyBytes.length = 32) (blks : Vector (BitVec 128) 17) :
    AbiCallOk onExit (pl.atomAddr armv8DecryptPar17Atom.id)
      (CodeAtomLoaded armv8DecryptPar17Atom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = dkPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufPtr⌝ ∗
          (roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            blocks17At bufPtr .full blks)
        post := fun _ _ =>
          roundKeys15At dkPtr dqDk (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          blocks17At bufPtr .full
            (blks.map (CryptoGames.AES256.aes256Dec (CryptoGames.HKDF.bytesToKey32 keyBytes))) } := by
  refine AbiCallOk.conseq
    (spec := armv8DecryptPar17InPlaceSpec dkPtr bufPtr dqDk
      (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blks)
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (armv8_decrypt_par17_inplace_atom_ok onExit pl dkPtr bufPtr dqDk
      (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) blks)
  dsimp only [armv8DecryptPar17InPlaceSpec]
  rw [armv8DecryptPar17_bytesToKey32 hkey]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Aes.Armv8Block
