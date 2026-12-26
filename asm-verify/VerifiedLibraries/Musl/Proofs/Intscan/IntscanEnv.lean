/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Pure.Intscan
public import VerifiedLibraries.Musl.Proofs.Intscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Intscan.RodataAtoms
public import VerifiedLibraries.Musl.Generated.IntscanIntscanV4

import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Environment, `.rodata` Helpers, & Epilogue Proofs for `__intscan`

Shared Tier-0 (`MidProg`) context, `SymId` constants, external callee contracts
(`intscanEnvCtx`, `arm64ExtSound_intscanEnvCtx`), `.rodata` table helpers (`intscanRodataMem`),
pure bitvector bridge lemmas, and verified epilogue + overflow-drain blocks (`B79..B99`) for
stock Zig 0.17.1 / musl 1.2.5 `__intscan`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Floatscan
open VerifiedLibraries.Musl.Generated.IntscanIntscanV4

public section

/-! ## 1. `SymId`s, Canonical Addresses, `MidProg`, & Callee Contracts -/

@[expose] def symShgetc : SymId := 0
@[expose] def symTable : SymId := 1
@[expose] def symShlim : SymId := 2
@[expose] def symErrnoLocation : SymId := 3
@[expose] def symShift : SymId := 4
@[expose] def symIntscan : SymId := 5

/-- Canonical `SymId → BitVec 64` address map for `intscanCanonAtom` under `pl`. -/
@[expose] def intscanCanonSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "__shgetc"
  | 1 => pl.atomAddr intscanTableCanonId
  | 2 => pl.symAddr "__shlim"
  | 3 => pl.symAddr "___errno_location"
  | 4 => pl.atomAddr intscanShiftCanonId
  | 5 => pl.atomAddr intscanCanonId
  | _ => 0#64

/-- Stack-need table for `intscan_l2` (`96` B frame, all callees `0` B). -/
@[expose] def intscanStackOf : SymId → Nat
  | 5 => 96
  | _ => 0

/-- Single-function `MidProg` registering `intscan_l2` at `symIntscan`. -/
@[expose] def intscanProg : MidProg :=
  MidProg.add MidProg.empty symIntscan { fn := intscan_l2, cc := 0 }

@[expose] def isShgetcV4Spec : V4CallSpec SepProp where
  cc := 1
  pre _ := ⌜False⌝
  post _ _ := ⌜False⌝

@[expose] def isShlimV4Spec (fPtr : BitVec 64) (p : BitVec 64 × BitVec 64 × BitVec 64) :
    V4CallSpec SepProp where
  cc := 2
  pre
    | [Val.int .w64 x0, Val.int .w64 _] => ⌜x0 = fPtr⌝ ∗ shFilePreShlim fPtr p.1 p.2.1 p.2.2
    | _ => ⌜False⌝
  post
    | [Val.int .w64 _, Val.int .w64 lim], [] =>
      let shend' := if lim ≠ 0#64 ∧ BitVec.slt lim (p.2.1 - p.1) then p.1 + lim else p.2.1
      shFileMem fPtr p.1 p.2.1 p.2.2 shend' lim (p.2.2 - p.1)
    | _, _ => ⌜False⌝

@[expose] def isErrnoLocationV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 3
  pre
    | [] => tpidrOwn .discarded tp
    | _ => ⌜False⌝
  post
    | [], [Val.int .w64 r] => tpidrOwn .discarded tp ∗ ⌜r = tp - 0xa4#64⌝
    | _, _ => ⌜False⌝

/-- External callee environment for `__intscan`. -/
@[expose] def intscanEnvCtx (symAddr : SymId → BitVec 64) (fPtr tp : BitVec 64) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty symAddr intscan_ccTable)
    |>.withCall symShgetc 1 isShgetcV4Spec)
    |>.withCallFam symShlim 2 (isShlimV4Spec fPtr))
    |>.withCall symErrnoLocation 3 (isErrnoLocationV4Spec tp)

private theorem extAdd {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackOf sym)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx abiSpec .sysv)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId v4Spec) stackOf .sysv :=
  arm64ExtSound_withCall hPrev hCc hSig
    (ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig hStack hPre hPost hOk)

private theorem extAddFam {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId}
    {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {abiSpec : α → AbiSpec} {v4Spec : α → V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hPre : ∀ x (rb : MachineRegs), (v4Spec x).pre (readCallConvArgs cc rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs),
      (abiSpec x).post rb rb' ⊢ (v4Spec x).post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId v4Spec) stackOf .sysv :=
  arm64ExtSound_withCallFam hPrev hCc hSig (fun x =>
    ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (hStack x) (hPre x) (hPost x) (hOk x))

/-- External callee soundness for `intscanEnvCtx`. -/
theorem arm64ExtSound_intscanEnvCtx {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {symAddr : SymId → BitVec 64} {fPtr tp : BitVec 64}
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (symAddr symShlim) ctx (shlimSpec fPtr rpos rend buf) .sysv)
    (hErrno : AbiCallOk onExit (symAddr symErrnoLocation) ctx (errnoLocationSpec tp) .sysv) :
    Arm64ExtSound onExit ctx (intscanEnvCtx symAddr fPtr tp) intscanStackOf .sysv := by
  unfold intscanEnvCtx
  refine extAdd ?_ rfl rfl (Nat.le_refl _) hErrno (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  refine extAddFam ?_ rfl rfl (fun _ => Nat.le_refl _) (fun p => hShlim p.1 p.2.1 p.2.2)
    (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  refine extAdd ?_ rfl rfl (Nat.le_refl _) (deadShgetc_ok onExit (symAddr symShgetc) ctx .sysv)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
  exact arm64ExtSound_empty symAddr intscan_ccTable _

theorem intscanEnvCtx_calls_shlim (symAddr : SymId → BitVec 64) (fPtr tp : BitVec 64)
    (rpos rend buf : BitVec 64) :
    (intscanEnvCtx symAddr fPtr tp).calls symShlim 2 (isShlimV4Spec fPtr (rpos, rend, buf)) := by
  unfold intscanEnvCtx
  apply Arm64EnvCtx.withCall_prev
  exact Arm64EnvCtx.withCallFam_self _ _ _ _ (rpos, rend, buf)

/-- Reducible `wpBlockTerm` shorthand for any block of `intscan_l2`. -/
abbrev IntscanWpBlk (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased intscanProg (intscanEnvCtx symAddr fPtr tp)
    { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
    (intscanEnvCtx symAddr fPtr tp) { tlsBase := 0#64 }
    intscan_l2 ab post post (fun o _ => onExit o) blk args

/-! ## 2. `.rodata` Ownership & State / Postcondition Predicates -/

/-- Persistent read-only ownership of `__intscan`'s two `.rodata` tables (`table` and `shift`). -/
@[expose] def intscanRodataMem (symAddr : SymId → BitVec 64) : SepProp :=
  ptsTo (symAddr symTable) .discarded intscanTableCanonAtom.bytes ∗
  ptsTo (symAddr symShift) .discarded intscanShiftCanonAtom.bytes

instance instSepPersistentIntscanRodataMem (symAddr : SymId → BitVec 64) :
    SepPersistent (intscanRodataMem symAddr) := by
  unfold intscanRodataMem; infer_instance

theorem intscanTableCanonAtom_bytes_eq : intscanTableCanonAtom.bytes = intscanTableBytes := by
  decide +kernel

theorem intscanShiftCanonAtom_bytes_eq : intscanShiftCanonAtom.bytes = intscanShiftTableList := by
  decide

private theorem roDataAtom_full_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
    hnorel hlen (by omega)
  simp only [BitVec.add_zero, List.drop_zero, ← hlen, List.take_length] at h
  exact h

/-- Convert `IntscanRodataBundle.canon.loaded pl` into `intscanRodataMem (intscanCanonSymAddr pl)`. -/
theorem intscanRodataBundle_canon_loaded_to_mem (pl : LinkPlacement) :
    IntscanRodataBundle.canon.loaded pl ⊢ intscanRodataMem (intscanCanonSymAddr pl) := by
  unfold IntscanRodataBundle.loaded IntscanRodataBundle.canon intscanRodataMem intscanCanonSymAddr
  exact sepConj_mono roDataAtom_full_ptsTo roDataAtom_full_ptsTo

/-- Active machine state owned across all blocks of `__intscan`. -/
@[expose] def intscanState (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (idx : Nat) (shcnt : BitVec 64) (errno : BitVec 32)
    (dq : Dfrac := .discarded) : SepProp :=
  shFileMem fPtr (bufPtr + BitVec.ofNat 64 idx) 0xffffffffffffffff#64
    bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
  ptsTo bufPtr dq bs ∗
  tpidrOwn .discarded tp ∗
  ptsToU32 (tp - 0xa4#64) .full errno ∗
  intscanRodataMem symAddr

/-- Target return postcondition for `__intscan` parameterized by `(retVal, endPos, shcnt', errno')`. -/
@[expose] def intscanRetPost (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (retVal : BitVec 64) (endPos : Nat)
    (shcnt' : BitVec 64) (errno' : BitVec 32) (dq : Dfrac := .discarded) : List Val → SepProp
  | [.int .w64 rv] =>
    ⌜rv = retVal⌝ ∗
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt' errno' dq
  | _ => ⌜False⌝

/-- Exact `intscanRetPost` for a pure `IntscanResult` starting from `pos`. -/
@[expose] def intscanResPost (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64)
    (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (res : IntscanResult) (dq : Dfrac := .discarded) : List Val → SepProp :=
  let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
  let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
  intscanRetPost symAddr fPtr bufPtr tp bs res.retVal (pos + res.consumed) shcnt'
    (res.errnoOpt.getD oldErrno) dq

/-! ## 3. Pure Bitvector & Table Lookup Helpers -/

theorem progArch_symAddr_intscan (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr tp : BitVec 64) (s : SymId) :
    (progArch arm64V4Arch .erased intscanProg (intscanEnvCtx symAddr fPtr tp) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (intscanEnvCtx symAddr fPtr tp) s = symAddr s := rfl

theorem trunc32_and_one_bne_zero (lim : BitVec 64) :
    (lim.truncate 32 &&& 1#32 != 0#32) = lim.getLsbD 0 := by
  have h0 : (lim.truncate 32 &&& 1#32).toNat = if lim.getLsbD 0 then 1 else 0 := by
    rw [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth,
        show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit_zero]
    have hmod : lim.toNat % 2 ^ 32 % 2 = lim.toNat % 2 := by omega
    rw [hmod]; cases h : decide (lim.toNat % 2 = 1) <;> simp_all <;> omega
  cases hlsb : lim.getLsbD 0
  · simp only [hlsb, Bool.false_eq_true, ↓reduceIte] at h0
    have heq : lim.truncate 32 &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [heq]; rfl
  · simp only [hlsb, ↓reduceIte] at h0
    have hne : lim.truncate 32 &&& 1#32 ≠ 0#32 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [h0] at this
    simp [hne]

theorem bv64_and_one_beq_zero (lim : BitVec 64) :
    (lim &&& 1#64 == 0#64) = !lim.getLsbD 0 := by
  have h0 : (lim &&& 1#64).toNat = if lim.getLsbD 0 then 1 else 0 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit_zero]
    cases h : decide (lim.toNat % 2 = 1) <;> simp_all <;> omega
  cases hlsb : lim.getLsbD 0
  · simp only [hlsb, Bool.false_eq_true, ↓reduceIte] at h0
    have heq : lim &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [heq]; rfl
  · simp only [hlsb, ↓reduceIte] at h0
    have hne : lim &&& 1#64 ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [h0] at this
    simp [hne]

theorem bv64_add_ofNat_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_ofNat_sub_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k + 1) - 1#64 = base + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bv64_add_ofNat_sub_two (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k + 1 + 1) - 2#64 = base + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem next_lt_of_ne_zero {bs : List (BitVec 8)} {k : Nat}
    (hLast : bs.getLast? = some 0#8) (hk : k < bs.length) (hne : bs[k] ≠ 0#8) :
    k + 1 < bs.length := by
  by_cases hlt : k + 1 < bs.length
  · exact hlt
  · exfalso
    have heq : k = bs.length - 1 := by omega
    have hget : bs.getLast? = some bs[k] := by
      rw [List.getLast?_eq_getElem?]; simp [heq]
    rw [hLast] at hget
    exact hne (Option.some.inj hget).symm

theorem sxtw_bv8 (b : BitVec 8) :
    BitVec.signExtend 64 (b.zeroExtend 32) = BitVec.ofNat 64 b.toNat := by
  revert b; decide

theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

theorem sxtw_negMask (neg : Bool) :
    ((if neg then (0xffffffff#64 : BitVec 64) else 0#64) <<< 32).sshiftRight 32 =
      if neg then 0xffffffffffffffff#64 else 0#64 := by
  cases neg <;> decide

theorem table_addr_eq_direct (base : BitVec 64) (b : BitVec 8) :
    base + BitVec.signExtend 64 (b.zeroExtend 32) + 1#64 =
      base + BitVec.ofNat 64 (b.toNat + 1) := by
  rw [sxtw_bv8, bv64_add_ofNat_one]

theorem table_getElem (b : BitVec 8) :
    intscanTableCanonAtom.bytes[b.toNat + 1]'(by rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega) =
      BitVec.ofNat 8 (intscanDigitVal b) := by
  have hlen : b.toNat + 1 < intscanTableBytes.length := by rw [intscanTableBytes_length]; omega
  simp only [intscanTableCanonAtom_bytes_eq, intscanTableBytes_getElem _ hlen, intscanTableByte_succ]

theorem ptsTo_encodeLE_w64_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

theorem ptsTo_encodeLE_w32_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl

theorem digitVal_lt_base_ne_zero {b : BitVec 8} {base : Nat} (hbase : base ≤ 36)
    (hd : intscanDigitVal b < base) : b ≠ 0#8 := by
  intro h0; subst h0; rw [intscanDigitVal_zero] at hd; omega

theorem u32_lt_iff_digitVal (b : BitVec 8) (base : BitVec 32) :
    BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal b)).zeroExtend 32) base =
      decide (intscanDigitVal b < base.toNat) := by
  have hd : intscanDigitVal b < 256 := by have := intscanDigitVal_le_255 b; omega
  rw [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : intscanDigitVal b < 2 ^ 32)]

theorem u32_le_iff_not_digitVal (b : BitVec 8) (base : BitVec 32) :
    BitVec.ule base ((BitVec.ofNat 8 (intscanDigitVal b)).zeroExtend 32) =
      decide (¬ intscanDigitVal b < base.toNat) := by
  have hd : intscanDigitVal b < 256 := by have := intscanDigitVal_le_255 b; omega
  rw [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : intscanDigitVal b < 2 ^ 32)]
  by_cases h : intscanDigitVal b < base.toNat
  · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega), decide_eq_true h]

theorem intscanPure_consumed_lt_of_valid {bufPtr : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) (base pok : BitVec 32) (lim : BitVec 64) :
    pos + (intscanPure (bs.drop pos) base pok lim).consumed < bs.length := by
  have hDropLast := hValid.drop_getLast?
  have hLenPos : 0 < (bs.drop pos).length := by simp; have := hValid.2.1; omega
  have hNul : (bs.drop pos)[(bs.drop pos).length - 1]'(by omega) = 0#8 := by
    rw [List.getLast?_eq_getElem?] at hDropLast
    have hget : (bs.drop pos)[(bs.drop pos).length - 1]? =
        some ((bs.drop pos)[(bs.drop pos).length - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rw [hget] at hDropLast
    exact Option.some.inj hDropLast
  have hLe := intscanPure_consumed_le_of_nul (bs.drop pos) base pok lim
    ((bs.drop pos).length - 1) (by omega) hNul
  have hDropLen : (bs.drop pos).length = bs.length - pos := List.length_drop
  omega

/-! ## 4. Shared Epilogue & Overflow-Drain Proofs (`B79..B99`) -/

/-- `B99` (`0x604`): return `x19`. -/
theorem wp_b99 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {retVal : BitVec 64} {endPos : Nat} {shcnt' : BitVec 64} {errno' : BitVec 32}
    {dq : Dfrac} :
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt' errno' dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs retVal endPos shcnt' errno' dq)
        99 [.int .w64 retVal] := by
  prog_steps
  dsimp only [intscanRetPost]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- `B97` (`0x5f4`): `__shlim(f, 0)` and return `0` (`pok == 0` bad hex prefix). -/
theorem wp_b97 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {errno : BitVec 32} {dq : Dfrac} :
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt errno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs 0#64 endPos
          (bufPtr - (bufPtr + BitVec.ofNat 64 endPos)) errno dq)
        97 [.int .w64 fPtr] := by
  unfold intscanState
  prog_steps_block
  have hPre :
      (shFileMem fPtr (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full errno ∗
       intscanRodataMem symAddr) ⊢
      |==> (shFilePreShlim fPtr (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64 bufPtr ∗
       (ptsTo bufPtr dq bs ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full errno ∗
        intscanRodataMem symAddr)) :=
    Entails.trans (sepConj_mono (shFileMem_to_preShlim ..) (Entails.refl _)) (bupd_frame_r _ _)
  refine Entails.trans hPre ?_
  prog_ext_call! (intscanEnvCtx_calls_shlim symAddr fPtr tp
    (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64 bufPtr) => _
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  prog_steps_block
  exact Entails.trans (by unfold intscanState shFileMem; sep_perm) wp_b99

/-- `B85` (`0x544`): branchless `(y ^ sxtw(negMask)) - sxtw(negMask)` and return. -/
theorem wp_b85 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {errno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y : BitVec 64) :
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt errno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs (if neg then -y else y) endPos shcnt errno dq)
        85 [.int .w64 y, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  prog_steps_block
  rw [sxtw_negMask, neg_xor_sub_eq]
  exact wp_b99

/-- `B84` (`0x53c`): post-`shunget` clamping against `lim`, `ERANGE`, and sign application. -/
theorem wp_b84 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y lim : BitVec 64) (errInit : Option (BitVec 32)) :
    let res :=
      if lim ≤ y then
        if !lim.getLsbD 0 && !neg then (lim - 1#64, some 34#32)
        else if lim < y then (lim, some 34#32)
        else (if neg then -y else y, errInit)
      else (if neg then -y else y, errInit)
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt (errInit.getD oldErrno) dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs res.1 endPos shcnt (res.2.getD oldErrno) dq)
        84 [.int .w64 lim, .int .w64 y, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  by_cases hLe : lim ≤ y
  · have hCond : BitVec.ule lim y = true := by simpa [BitVec.le_def, BitVec.ule] using hLe
    prog_branch_true
    prog_steps_block
    cases hLsb : lim.getLsbD 0
    · have hBit : (lim.truncate 32 &&& 1#32 != 0#32) = false := by
        rw [trunc32_and_one_bne_zero, hLsb]
      prog_branch_false
      prog_steps_block
      cases neg
      · prog_branch_false
        prog_steps_block
        unfold intscanState
        prog_ext_call! => errPtr
        refine Entails.trans (by sep_perm : _ ⊢ ⌜errPtr = tp - 0xa4#64⌝ ∗ _)
          (pure_sepConj_elim_left fun hErr => by
            subst hErr
            prog_steps_block
            rw [ptsTo_encodeLE_w32_eq]
            simp only [hLe, Bool.not_false, Bool.and_true, ↓reduceIte, Option.getD_some]
            exact Entails.trans (by unfold intscanState; sep_perm) wp_b99)
      · prog_branch_true
        prog_steps_block
        by_cases hLt : lim < y
        · have hCond2 : BitVec.ule y lim = false := by
            rw [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hLt; omega
          prog_branch_false
          prog_steps_block
          unfold intscanState
          prog_ext_call! => errPtr
          refine Entails.trans (by sep_perm : _ ⊢ ⌜errPtr = tp - 0xa4#64⌝ ∗ _)
            (pure_sepConj_elim_left fun hErr => by
              subst hErr
              prog_steps_block
              rw [ptsTo_encodeLE_w32_eq]
              simp only [hLe, hLt, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                Option.getD_some]
              exact Entails.trans (by unfold intscanState; sep_perm) wp_b99)
        · have hCond2 : BitVec.ule y lim = true := by
            rw [BitVec.ule, decide_eq_true_eq]; rw [BitVec.lt_def] at hLt; omega
          prog_branch_true
          simp only [hLe, hLt, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact wp_b85 true y
    · have hBit : (lim.truncate 32 &&& 1#32 != 0#32) = true := by
        rw [trunc32_and_one_bne_zero, hLsb]
      prog_branch_true
      prog_steps_block
      by_cases hLt : lim < y
      · have hCond2 : BitVec.ule y lim = false := by
          rw [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hLt; omega
        prog_branch_false
        prog_steps_block
        unfold intscanState
        prog_ext_call! => errPtr
        refine Entails.trans (by sep_perm : _ ⊢ ⌜errPtr = tp - 0xa4#64⌝ ∗ _)
          (pure_sepConj_elim_left fun hErr => by
            subst hErr
            prog_steps_block
            rw [ptsTo_encodeLE_w32_eq]
            simp only [hLe, hLt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Option.getD_some]
            exact Entails.trans (by unfold intscanState; sep_perm) wp_b99)
      · have hCond2 : BitVec.ule y lim = true := by
          rw [BitVec.ule, decide_eq_true_eq]; rw [BitVec.lt_def] at hLt; omega
        prog_branch_true
        simp only [hLe, hLt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact wp_b85 neg y
  · have hCond : BitVec.ule lim y = false := by
      rw [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.le_def] at hLe; omega
    prog_branch_false
    simp only [hLe, ↓reduceIte]
    exact wp_b85 neg y

/-- `B83` (`0x530`): `rpos -= 1` then `B84`. -/
theorem wp_b83 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y lim : BitVec 64) (errInit : Option (BitVec 32)) :
    let res :=
      if lim ≤ y then
        if !lim.getLsbD 0 && !neg then (lim - 1#64, some 34#32)
        else if lim < y then (lim, some 34#32)
        else (if neg then -y else y, errInit)
      else (if neg then -y else y, errInit)
    intscanState symAddr fPtr bufPtr tp bs (endPos + 1) shcnt (errInit.getD oldErrno) dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs res.1 endPos shcnt (res.2.getD oldErrno) dq)
        83 [.int .w64 lim, .int .w64 fPtr, .int .w64 y,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  unfold intscanState shFileMem
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  exact Entails.trans (by unfold intscanState shFileMem; sep_perm) (wp_b84 neg y lim errInit)

/-- `B82` (`0x528`): `shunget` (`shlim = 0` so `rpos -= 1`) then `B84` (`ovf = false`). -/
theorem wp_b82 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y lim : BitVec 64) :
    let fin := intscanFinish neg y false lim
    intscanState symAddr fPtr bufPtr tp bs (endPos + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
        82 [.int .w64 lim, .int .w64 fPtr, .int .w64 y,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  unfold intscanState shFileMem
  prog_steps_block
  have hFin := intscanFinish_eq_c_epilogue neg y false lim
  dsimp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hFin
  rw [← hFin]
  exact Entails.trans (by unfold intscanState shFileMem; sep_perm) (wp_b83 neg y lim none)

/-- `B89` (`0x598`): overflow epilogue (`errno = 34`, `y = lim`, `neg = if lim&1 then false else neg`),
    then `shunget` (`B83`) → `B84`, matching `intscanFinish neg _ true lim`. -/
theorem wp_b89 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (yAny lim : BitVec 64) :
    let fin := intscanFinish neg yAny true lim
    intscanState symAddr fPtr bufPtr tp bs (endPos + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
        89 [.int .w64 lim, .int .w64 fPtr, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  unfold intscanState shFileMem
  prog_steps_block
  prog_ext_call! => errPtr
  refine Entails.trans (by sep_perm : _ ⊢ ⌜errPtr = tp - 0xa4#64⌝ ∗ _)
    (pure_sepConj_elim_left fun hErr => by
      subst hErr
      prog_steps_block
      rw [ptsTo_encodeLE_w32_eq]
      have hNegSel :
          BitVec.zeroExtend 64
            (if (lim &&& 1#64 == 0#64) = true
             then (if neg then (0xffffffff#64 : BitVec 64) else 0#64).truncate 32
             else 0#32) =
          (if (if lim.getLsbD 0 then false else neg) then 0xffffffff#64 else 0#64) := by
        rw [bv64_and_one_beq_zero]
        cases lim.getLsbD 0 <;> cases neg <;> rfl
      rw [hNegSel]
      have hFin := intscanFinish_eq_c_epilogue neg yAny true lim
      dsimp only [Bool.true_and, ↓reduceIte] at hFin
      rw [← hFin]
      exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
        (wp_b83 (if lim.getLsbD 0 then false else neg) lim lim (some 34#32)))

/-- `B87` (`0x56c`): overflow drain loop consuming all remaining valid digits in `base`,
    then jumping to `B89`. -/
theorem wp_b87 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (yAny lim : BitVec 64) :
    ∀ (rem idx : Nat), bs.length - idx = rem → idx < bs.length →
      let endPos := intscanDrain bs idx base
      let fin := intscanFinish neg yAny true lim
      intscanState symAddr fPtr bufPtr tp bs idx shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
          87 [.int .w64 lim, .int .w64 (BitVec.ofNat 64 base), .int .w64 fPtr,
              .int .w64 (if neg then 0xffffffff#64 else 0#64), .int .w64 (symAddr symTable)] := by
  intro rem
  induction rem with
  | zero => intro idx hrem hlt; omega
  | succ rem ih =>
    intro idx hrem hlt
    dsimp only
    have hNe : bufPtr + BitVec.ofNat 64 idx ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    unfold intscanState shFileMem intscanRodataMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hTAddr : symAddr symTable + BitVec.signExtend 64 (bs[idx].zeroExtend 32) + 1#64 =
        symAddr symTable + BitVec.ofNat 64 (bs[idx].toNat + 1) := table_addr_eq_direct _ _
    have hTLen : bs[idx].toNat + 1 < intscanTableCanonAtom.bytes.length := by
      rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
    rw [hTAddr]
    prog_steps_block
    rw [table_getElem]
    have hBase32 : (BitVec.ofNat 64 base).truncate 32 = BitVec.ofNat 32 base := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
    rw [hBase32]
    by_cases hd : intscanDigitVal bs[idx] < base
    · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32)
          (BitVec.ofNat 32 base) = true := by
        rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact decide_eq_true hd
      prog_branch_true
      rw [intscanDrain_step_digit bs idx base hlt hd]
      have hNext : idx + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hlt (digitVal_lt_base_ne_zero hBaseHi hd)
      exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
        (ih (idx + 1) (by omega) hNext)
    · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32)
          (BitVec.ofNat 32 base) = false := by
        rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
        exact decide_eq_false hd
      prog_branch_false
      rw [intscanDrain_step_stop bs idx base hlt hd]
      exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
        (wp_b89 neg yAny lim)

/-- `B81` (`0x510`): post-accumulation merge — checks whether current byte `bs[idx]` is a valid
    digit (overflow → `B87` drain + `ERANGE`) or not (no overflow → `B82` `shunget` + `B84`). -/
theorem wp_b81 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (neg : Bool) (y lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let ovf := decide (intscanDigitVal bs[idx] < base)
    let endPos := if ovf then intscanDrain bs (idx + 1) base else idx
    let fin := intscanFinish neg y ovf lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
        81 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim,
            .int .w64 (BitVec.ofNat 64 base), .int .w64 fPtr, .int .w64 y,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  unfold intscanState intscanRodataMem
  prog_steps_block
  rw [progArch_symAddr_intscan, trunc32_zext64_bv8, table_addr_eq_direct]
  rw [show symAddr 1 = symAddr symTable from rfl]
  have hTLen : bs[idx].toNat + 1 < intscanTableCanonAtom.bytes.length := by
    rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
  prog_steps_block
  rw [table_getElem]
  have hBase32 : (BitVec.ofNat 64 base).truncate 32 = BitVec.ofNat 32 base := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
  rw [hBase32]
  by_cases hd : intscanDigitVal bs[idx] < base
  · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32)
        (BitVec.ofNat 32 base) = true := by
      rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      exact decide_eq_true hd
    prog_branch_true
    simp only [hd, decide_true, ↓reduceIte]
    have hNext : idx + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hIdx (digitVal_lt_base_ne_zero hBaseHi hd)
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm)
      (wp_b87 hValid base hBaseLo hBaseHi neg y lim (bs.length - (idx + 1)) (idx + 1) rfl hNext)
  · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[idx])).zeroExtend 32)
        (BitVec.ofNat 32 base) = false := by
      rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)]
      exact decide_eq_false hd
    prog_branch_false
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm) (wp_b82 neg y lim)

/-- `B80` (`0x50c`): sets `base = 10` and jumps to `B81`. -/
theorem wp_b80 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let ovf := decide (intscanDigitVal bs[idx] < 10)
    let endPos := if ovf then intscanDrain bs (idx + 1) 10 else idx
    let fin := intscanFinish neg y ovf lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
        80 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim, .int .w64 fPtr, .int .w64 y,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  exact wp_b81 hValid 10 (by omega) (by omega) neg y lim idx hIdx

/-- `B79` (`0x504`): base-10 post-loop bridge (`w21 = c - '0' ≤ 9` → `B80`, else `B82`). -/
theorem wp_b79 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (neg : Bool) (y lim : BitVec 64) (idx : Nat) (hIdx : idx < bs.length) :
    let ovf := decide (intscanDigitVal bs[idx] < 10)
    let endPos := if ovf then intscanDrain bs (idx + 1) 10 else idx
    let fin := intscanFinish neg y ovf lim
    intscanState symAddr fPtr bufPtr tp bs (idx + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs fin.1 endPos shcnt (fin.2.getD oldErrno) dq)
        79 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 lim,
            .int .w64 ((bs[idx].zeroExtend 32 - 0x30#32).zeroExtend 64),
            .int .w64 fPtr, .int .w64 y,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  prog_steps_block
  by_cases hd : intscanDigitVal bs[idx] < 10
  · have hCond : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = false := by
      have hlt10 := (intscanDigitVal_lt10_iff bs[idx]).mp hd
      rw [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hlt10
      have h9 : (9#32 : BitVec 32).toNat = 9 := rfl
      have h10 : (10#32 : BitVec 32).toNat = 10 := rfl
      omega
    prog_branch_false
    exact wp_b80 hValid neg y lim idx hIdx
  · have hCond : BitVec.ult 9#32 (bs[idx].zeroExtend 32 - 0x30#32) = true := by
      have hnot : ¬ (bs[idx].zeroExtend 32 - 0x30#32 < 10#32) :=
        fun h => hd ((intscanDigitVal_lt10_iff bs[idx]).mpr h)
      rw [BitVec.ult, decide_eq_true_eq]; rw [BitVec.lt_def] at hnot
      have h9 : (9#32 : BitVec 32).toNat = 9 := rfl
      have h10 : (10#32 : BitVec 32).toNat = 10 := rfl
      omega
    prog_branch_true
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wp_b82 neg y lim

end

end VerifiedLibraries.Musl.Intscan
