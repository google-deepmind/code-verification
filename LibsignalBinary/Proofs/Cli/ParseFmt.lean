/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmtPath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmtAddrText -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ParseFmt2
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseAddressDecomp

/-!
# `libsignal_cli::address` & Formatting Re-Exports (`Cli.ParseFmt`)

Re-exports `stores_path_*` (`Cli.ParseFmtPath`) and `stores_address_text_*` (`Cli.ParseFmtAddrText`),
and proves `cli_address_atom_ok` (`118i`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent
  Entails ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add bupd_intro bupd_mono bupd_frame_l bupd_frame_r
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec memrchrSym memrchrSpec
  memrchr_sym_ok rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom)
open VerifiedLibraries.RustStd.Pure (findLastByte findLastByte_some_props)
open CryptoVerification.LibsignalTripleRatchetRepr (kindByte pniPrefix pniPrefix_word
  tryParseHyphenated serviceIdParse uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ServiceIdAt)
open LibsignalBinary.Proofs.Cli.ParseDefs (parseDecimalU8Digits parseDeviceIdBytes parseCliAddress
  CliAddressOwn CliOptAddressOwn ServiceIdOptOwn serviceIdParseSym serviceIdParseSpec
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Generated.Cli (rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom)
open GeneratedLean.VDec.CliV5ParseAddressDecomp (cliParseAddress_ccTable cliParseAddress_hints
  cliParseAddress_l2 cliParseAddress_lowerSoundWith)

abbrev addressAtom := rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom

export LibsignalBinary.Proofs.Cli.ParseFmtPath (storesPathSpec storesPathSpec_frameX16
  storesPathSpec_frameX30 stores_path_atom_ok stores_path_stores_atom_ok)
export LibsignalBinary.Proofs.Cli.ParseFmtAddrText (stores_address_text_code_ok
  stores_address_text_atom_ok stores_address_text_stores_atom_ok)

/-! ## 4. `libsignal_cli::address` (`addressAtom`, `118i`) -/

/-- Exact heap allocation size requested by `libsignal_cli::address(bs)` (`0` on `None`, `name.length` on `Some`). -/
@[expose] def cliAddressAllocLen (bs : List (BitVec 8)) : Nat :=
  match parseCliAddress uuidTryParse bs with | some (nameBs, _) => nameBs.length | none => 0

/-- `AbiSpec` for `libsignal_cli::address(sretPtr @ x0, strPtr @ x1, strLen @ x2) -> Option<ProtocolAddress>`. -/
@[expose] def cliAddressSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1200 + m.mallocStackNeed
  pre := fun rb =>
    let allocLen := cliAddressAllocLen bs
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let allocLen := cliAddressAllocLen bs
    CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
    ptsTo strPtr dqStr bs ∗
    m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen)

#derive_abi_frames cliAddressSpec

/-! ### Pure Bit-Vector & Parser Helpers -/

private theorem serviceIdParse_some_len {s : List (BitVec 8)} {sid : Bool × List.Vector (BitVec 8) 16}
    (h : serviceIdParse uuidTryParse s = some sid) : s.length = 36 ∨ s.length = 40 := by
  unfold serviceIdParse tryParseHyphenated at h
  have hpni : pniPrefix.length = 4 := by rw [pniPrefix_word]; rfl
  by_cases hp : pniPrefix.isPrefixOf s = true
  · simp only [hp, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    have hpre : 4 ≤ s.length := hpni ▸ List.IsPrefix.length_le (List.isPrefixOf_iff_prefix.mp hp)
    dsimp [CryptoVerification.LibsignalTripleRatchetRepr.hyphenatedLength] at *
    simp only [List.length_drop, hpni] at *; right; omega
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨_, htry, _⟩; split at htry <;> try cases htry
    left; assumption

private theorem kindByte_zext32_ne2 (pni : Bool) :
    (BitVec.zeroExtend 32 (kindByte pni) == 2#32) = false := by cases pni <;> decide

private theorem slice_split_at_byte {bs : List (BitVec 8)} {idx : Nat} (hlt : idx < bs.length) :
    bs = bs.take idx ++ [bs[idx]'hlt] ++ bs.drop (idx + 1) := by
  conv_lhs => rw [← List.take_append_drop idx bs]
  rw [List.drop_eq_getElem_cons hlt, List.append_assoc]; rfl

private theorem zext32_sub48_ult9_iff (b : BitVec 8) :
    (9#32 : BitVec 32).ult (BitVec.zeroExtend 32 b - 0x30#32) = true ↔ 9 < (b - 0x30#8).toNat := by
  revert b; decide

private theorem zext32_bne43_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b != 0x2b#32) = true) ↔ b ≠ 0x2b#8 := by
  revert b; decide

private theorem zext64_sub48_eq {b : BitVec 8} (hle : ¬(9 < (b - 0x30#8).toNat)) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32) =
      BitVec.ofNat 64 (b - 0x30#8).toNat := by
  have hz : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32) =
      BitVec.zeroExtend 64 (b - 0x30#8) := by revert b hle; decide
  rw [hz]; bv_omega

private theorem parseDecimalU8Digits_gt9 (acc : Nat) {b : BitVec 8} (rest : List (BitVec 8))
    (h : 9 < (b - 0x30#8).toNat) : parseDecimalU8Digits acc (b :: rest) = none := by
  unfold parseDecimalU8Digits; simp only [h, ↓reduceIte]

private theorem parseDecimalU8Digits_step_ok {acc d : Nat} {b : BitVec 8} (rest : List (BitVec 8))
    (hd : (b - 0x30#8).toNat = d) (hle : d ≤ 9) (hlt : acc * 10 + d < 256) :
    parseDecimalU8Digits acc (b :: rest) = parseDecimalU8Digits (acc * 10 + d) rest := by
  conv_lhs => unfold parseDecimalU8Digits
  simp only [hd, show ¬(9 < d) by omega, show ¬(256 ≤ acc * 10 + d) by omega, ↓reduceIte]

private theorem parseDecimalU8Digits_step_ovf {acc d : Nat} {b : BitVec 8} (rest : List (BitVec 8))
    (hd : (b - 0x30#8).toNat = d) (hge : 256 ≤ acc * 10 + d) :
    parseDecimalU8Digits acc (b :: rest) = none := by
  conv_lhs => unfold parseDecimalU8Digits
  by_cases h9 : 9 < d
  · simp only [hd, h9, ↓reduceIte]
  · simp only [hd, h9, hge, ↓reduceIte]

private theorem parseDeviceIdBytes_one {b0 : BitVec 8} (h43 : b0 ≠ 0x2b#8) (h45 : b0 ≠ 0x2d#8) :
    parseDeviceIdBytes [b0] = match parseDecimalU8Digits 0 [b0] with
      | none => none | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none := by
  revert b0 h43 h45; decide

private theorem parseDeviceIdBytes_cons2 (b0 b1 : BitVec 8) (rest' : List (BitVec 8)) :
    parseDeviceIdBytes (b0 :: b1 :: rest') =
      match parseDecimalU8Digits 0 (if b0 = 0x2b#8 then b1 :: rest' else b0 :: b1 :: rest') with
      | none => none | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none := by
  unfold parseDeviceIdBytes; split
  · rename_i h; simp at h
  · rename_i h; simp at h
  · rename_i h; simp at h
  · rename_i h; obtain ⟨rfl, rfl⟩ := List.cons.inj h
    by_cases hb : b0 = 0x2b#8 <;> (simp only [hb, ↓reduceIte]; rfl)

private theorem b18_sle0_iff {v : Nat} (hv : v < 256) :
    BitVec.sle ((BitVec.ofNat 32 v <<< 24).sshiftRight 24) 0#32 = true ↔ ¬(1 ≤ v ∧ v ≤ 127) := by
  have h : ∀ w : BitVec 8, BitVec.sle ((BitVec.zeroExtend 32 w <<< 24).sshiftRight 24) 0#32 = true ↔
      ¬(1 ≤ w.toNat ∧ w.toNat ≤ 127) := by decide
  have hw := h (BitVec.ofNat 8 v)
  have heq : BitVec.zeroExtend 32 (BitVec.ofNat 8 v) = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hv]
  have htn : (BitVec.ofNat 8 v).toNat = v := by simp [Nat.mod_eq_of_lt hv]
  rwa [heq, htn] at hw

private theorem b24_acc10_eq {acc : Nat} (hacc : acc < 256) :
    (((BitVec.ofNat 64 acc).truncate 32 &&& 0xff#32) +
      (BitVec.zeroExtend 32 ((BitVec.ofNat 64 acc).truncate 8) <<< 2)) <<< 1 =
      BitVec.ofNat 32 (acc * 10) := by
  have h : ∀ w : BitVec 8,
      (((BitVec.zeroExtend 64 w).truncate 32 &&& 0xff#32) +
        (BitVec.zeroExtend 32 ((BitVec.zeroExtend 64 w).truncate 8) <<< 2)) <<< 1 =
        BitVec.ofNat 32 (w.toNat * 10) := by decide
  have hw := h (BitVec.ofNat 8 acc)
  have heq : BitVec.zeroExtend 64 (BitVec.ofNat 8 acc) = BitVec.ofNat 64 acc := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hacc]
  have htn : (BitVec.ofNat 8 acc).toNat = acc := by simp [Nat.mod_eq_of_lt hacc]
  rwa [heq, htn] at hw

private theorem b24_ovf_iff {acc : Nat} (hacc : acc < 256) :
    ((BitVec.ofNat 32 (acc * 10) &&& 0xf00#32 != 0#32) = true) ↔ 256 ≤ acc * 10 := by
  have h : ∀ w : BitVec 8,
      ((BitVec.ofNat 32 (w.toNat * 10) &&& 0xf00#32 != 0#32) = true) ↔ 256 ≤ w.toNat * 10 := by decide
  have hw := h (BitVec.ofNat 8 acc)
  have htn : (BitVec.ofNat 8 acc).toNat = acc := by simp [Nat.mod_eq_of_lt hacc]
  rwa [htn] at hw

private theorem b26_sum_eq {acc10 d : Nat} (ha : acc10 < 256) (hd : d ≤ 9) :
    ((BitVec.ofNat 64 acc10).truncate 32 &&& 0xff#32) +
      BitVec.zeroExtend 32 ((BitVec.ofNat 64 d).truncate 8) =
      BitVec.ofNat 32 (acc10 + d) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((BitVec.ofNat 64 acc10).truncate 32 &&& 0xff#32).toNat = acc10 := by
    have : ∀ w : BitVec 8, ((BitVec.zeroExtend 64 w).truncate 32 &&& 0xff#32).toNat = w.toNat := by decide
    have hw := this (BitVec.ofNat 8 acc10)
    have heq : BitVec.zeroExtend 64 (BitVec.ofNat 8 acc10) = BitVec.ofNat 64 acc10 := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha]
    simpa [heq, Nat.mod_eq_of_lt ha] using hw
  have h2 : (BitVec.zeroExtend 32 ((BitVec.ofNat 64 d).truncate 8)).toNat = d := by
    have : ∀ w : BitVec 8, (BitVec.zeroExtend 32 ((BitVec.zeroExtend 64 w).truncate 8)).toNat = w.toNat := by
      decide
    have hw := this (BitVec.ofNat 8 d)
    have heq : BitVec.zeroExtend 64 (BitVec.ofNat 8 d) = BitVec.ofNat 64 d := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : d < 256)]
    simpa [heq, Nat.mod_eq_of_lt (by omega : d < 256)] using hw
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1, h2]

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem b26_ovf_iff {s : Nat} (hs : s < 512) :
    ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s >>> 8) &&& 1#64 == 0#64) = true) ↔ s < 256 := by
  have h : ∀ w : BitVec 9,
      ((BitVec.zeroExtend 64 (BitVec.ofNat 32 w.toNat >>> 8) &&& 1#64 == 0#64) = true) ↔
        w.toNat < 256 := by decide
  have hw := h (BitVec.ofNat 9 s)
  have htn : (BitVec.ofNat 9 s).toNat = s := by simp [Nat.mod_eq_of_lt hs]
  rwa [htn] at hw

private theorem bv64_and_signbit_zero_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h63 : i = 63
  · subst h63
    have hbit : (BitVec.ofNat 64 n).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [show (63 : Nat) < 64 by omega, decide_true, Bool.true_and]
      have hdiv : n / 2 ^ 63 = 0 := Nat.div_eq_of_lt hn
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    rw [← BitVec.getLsbD_eq_getElem, hbit]; rfl
  · have hmask : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      rw [← BitVec.getLsbD_eq_getElem]
      have : ∀ j : Fin 64, j.val ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD j.val = false := by
        decide
      exact this ⟨i, hi⟩ h63
    rw [hmask]; simp

/-! ### Local V5 Bridge & Memory Helpers -/

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private abbrev sretPre (spec : AbiSpec) (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  spec.pre { regsOfGpr xs with x8 := sretPtr }

private abbrev sretPost (spec : AbiSpec) (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  spec.post { regsOfGpr xs with x8 := sretPtr } default

private theorem stackOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem symAddrOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem abiCallOk_of_midFn_ext_extra
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (extraSymAddr : SymId → BitVec 64)
    (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack .sysv abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_self_of_not_mem callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_self_of_not_mem callees hSelfNotIn] using hRes

private theorem abiCallOk_of_init_sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (len : Nat) (sn : Nat)
    (P : MachineRegs → SepProp) (Q : MachineRegs → MachineRegs → SepProp)
    (h : ∀ initBs : List (BitVec 8), initBs.length = len →
      AbiCallOk onExit entry ctx
        { stackNeed := sn
          pre := fun rb => ptsTo sretPtr .full initBs ∗ P rb
          post := Q }) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => ptsToUninit sretPtr len ∗ P rb
        post := Q } := by
  intro rb n halign hsp; dsimp only
  refine AtomSep.Reaches.mono_pre
    (P' := ptsToUninit sretPtr len ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp n ∗ P rb))
    (by sep_perm) ?_
  refine AtomSep.Reaches.materialize_uninit sretPtr len fun initBs hlen => ?_
  exact AtomSep.Reaches.mono_pre (by dsimp only; sep_perm) (h initBs hlen rb n halign hsp)

private theorem entails_pull_pure {φ : Prop} {C P Q : SepProp} [SepPersistent C]
    (h : φ → P ⊢ Q) : (C ∗ (⌜φ⌝ ∗ P)) ⊢ Q :=
  Entails.trans (by sep_cancel) (pure_sepConj_elim_left h)

private def serviceIdParseAnySretSpec (strPtr : BitVec 64) (dqStr : Dfrac)
    (str : List (BitVec 8)) : AbiSpec where
  stackNeed := 1104
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 str.length ∧
      str.length < 2 ^ 63 ∧ rb.x8.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x8 17 ∗ ptsTo strPtr dqStr str
  post := fun rb _ =>
    ServiceIdOptOwn rb.x8 .full (serviceIdParse uuidTryParse str) ∗ ptsTo strPtr dqStr str

private theorem serviceIdParse_anySret_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8))
    (h : ∀ sretPtr, AbiCallOk onExit entry ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) :
    AbiCallOk onExit entry ctx (serviceIdParseAnySretSpec strPtr dqStr str) := by
  intro rb n halign hsp
  have h1 := h rb.x8 rb n halign hsp
  refine AtomSep.Reaches.mono_pre ?_ h1
  dsimp only [serviceIdParseAnySretSpec, serviceIdParseSpec]
  simp only [true_and]; exact Entails.rfl

private theorem ptsTo_split_prefix_len {addr : BitVec 64} {bs : List (BitVec 8)} {k n : Nat}
    (hlen : bs.length = n) (hkn : k ≤ n) (hn : n ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsTo addr .full (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega)]

private theorem leBytes64_word64_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
      2 ^ 24 * b3.toNat + 2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat +
      2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat)) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  simp only [leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]; omega)

private theorem ptsTo_eq_ptsToU64_of_len8 {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 8) : ∃ w : BitVec 64, ptsTo addr .full bs = ptsToU64 addr .full w := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
    2 ^ 24 * b3.toNat + 2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat +
    2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat), ?_⟩
  simp only [ptsToU64, leBytes64_word64_8]

private theorem ptsTo_eq_ptsToU8_of_len1 {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 1) : ∃ b : BitVec 8, ptsTo addr .full bs = ptsToU8 addr .full b := by
  rcases bs with _ | ⟨b0, _ | _⟩ <;> simp at hlen
  exact ⟨b0, rfl⟩

private theorem ptsTo_cons {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {rest : List (BitVec 8)}
    (h : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsToU8 addr dq b ∗ ptsTo (addr + 1#64) dq rest) := by
  change ptsTo addr dq ([b] ++ rest) = _; rw [ptsTo_append (by simp; omega)]; rfl

private theorem alloca32_split_12_17_3 (a : BitVec 64) :
    ptsToUninit a 32 =
      (ptsToUninit a 12 ∗ ptsToUninit (a + 12#64) 17 ∗ ptsToUninit (a + 29#64) 3) := by
  have h1 := AtomSep.ptsToUninit_split a 12 20 (by omega)
  have h2 := AtomSep.ptsToUninit_split (a + 12#64) 17 3 (by omega)
  have haddr : a + 12#64 + 17#64 = a + 29#64 := by bv_omega
  rw [haddr] at h2
  rw [show (32 : Nat) = 12 + 20 by rfl, h1, show (20 : Nat) = 17 + 3 by rfl, h2]

private theorem alloca32_reclaim_17 {a : BitVec 64} {bs17 : List (BitVec 8)}
    (hlen : bs17.length = 17) :
    (ptsToUninit a 12 ∗ ptsTo (a + 12#64) .full bs17 ∗ ptsToUninit (a + 29#64) 3) ⊢
      |==> ptsToUninit a 32 := by
  have h1 : ptsTo (a + 12#64) .full bs17 ⊢ |==> ptsToUninit (a + 12#64) 17 :=
    AtomSep.stackFrame_ptsTo_to_uninit_len hlen
  refine Entails.trans (AtomSep.sepConj_mono_right (ptsToUninit a 12)
    (AtomSep.sepConj_mono_left (ptsToUninit (a + 29#64) 3) h1)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right (ptsToUninit a 12) (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine bupd_mono ?_
  rw [alloca32_split_12_17_3 a]; sep_perm

private theorem bupd_elim_wpBlock_27 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {args : List Val} :
    (|==> wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      cliParseAddress_l2 ab post tailPost onExit 27 args) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        cliParseAddress_l2 ab post tailPost onExit 27 args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fn := cliParseAddress_l2) (fuel := 2) (blkId := 27) (postBupd := false)
    (fun h => by cases h) (by decide)

set_option maxHeartbeats 800000 in
theorem cli_address_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dqStr bs physAvail slotsAvail) := by
  let allocLen := cliAddressAllocLen bs
  let nameBs : List (BitVec 8) :=
    match findLastByte bs 0x2e#8 with | some idx => bs.take idx | none => []
  have hcode_self : ctx ⊢ CodeAtomLoaded addressAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hcode_mr : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dqStr bs) :=
    (memrchr_sym_ok strPtr dqStr bs hpl.sym_memrchr).mono_ctx hcode_mr
  have hsid : AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
      (serviceIdParseAnySretSpec strPtr dqStr nameBs) :=
    serviceIdParse_anySret_ok strPtr dqStr nameBs (fun sp => hext.service_id_parse_ok sp strPtr dqStr nameBs)
  have hshim : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx
      rustNoAllocShimSpec :=
    rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx
  have halloc : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
    rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqStr nameBs) :=
    (memcpy_uninit_sym_ok dqStr nameBs hpl.sym_memcpy).mono_ctx hcode_mc
  let callees : List (Arm64ExtCallee onExit ctx cliParseAddress_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 2 (pl.symAddr memrchrSym)
        (gprPre (memrchrSpec strPtr dqStr bs)) (gprPost (memrchrSpec strPtr dqStr bs))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemrchr,
      Arm64ExtCallee.ofAbiCallOkSret 1 2 2 (pl.symAddr serviceIdParseSym)
        (sretPre (serviceIdParseAnySretSpec strPtr dqStr nameBs))
        (sretPost (serviceIdParseAnySretSpec strPtr dqStr nameBs))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hsid,
      Arm64ExtCallee.ofAbiCallOk 3 4 0 0 (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
        (gprPre rustNoAllocShimSpec) (gprPost rustNoAllocShimSpec)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 4 5 2 1 (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym)
        (gprPre (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
        (gprPost (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc,
      Arm64ExtCallee.ofAbiCallOk 5 6 3 1 (pl.symAddr "memcpy")
        (gprPre (memcpyUninitSpec dqStr nameBs)) (gprPost (memcpyUninitSpec dqStr nameBs))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy ]
  let extraSym : SymId → BitVec 64 := fun s =>
    if s == 2 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" else 0#64
  have hMain := abiCallOk_of_init_sret (onExit := onExit) (entry := pl.atomAddr addressAtom.id)
    (ctx := ctx) sretPtr 32 (1200 + m.mallocStackNeed)
    (fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
        bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
      ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
      ptsTo strPtr dqStr bs ∗
      m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen))
    (fun initBs hinit => by
      let specInit : AbiSpec :=
        { stackNeed := 1200 + m.mallocStackNeed
          pre := fun rb =>
            ptsTo sretPtr .full initBs ∗
            ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
              bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
              optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
            ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail
          post := fun _ _ =>
            CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
            ptsTo strPtr dqStr bs ∗
            m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen) }
      refine abiCallOk_of_midFn_ext_extra 100 0 3 0 (abiSpec := specInit)
        cliParseAddress_l2 callees extraSym (96 + Nat.max 1104 m.mallocStackNeed)
        (gprPre specInit) (gprPost specInit)
        (fun rb => by dsimp only [gprPre, regsOfGpr, specInit, aapcs64GprVals]; sep_perm)
        (fun _ _ => Entails.rfl)
        (fun envCtx _ _ _ hCalls =>
          cliParseAddress_lowerSoundWith onExit pl ctx envCtx (Nat.max 1104 m.mallocStackNeed)
            (fun d => Arm64ExtCallee.stackOf 100 (96 + Nat.max 1104 m.mallocStackNeed) callees d.sym)
            hcode_self
            (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers addressAtom.id)))
            (by
              intro d hd
              simp only [cliParseAddress_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, memrchrSpec, serviceIdParseAnySretSpec,
                  rustNoAllocShimSpec, rdlAllocSpec, memcpyUninitSpec])
            (Arm64ExtCallee.lowerCallsBridge hCalls (by
              intro d hd
              simp only [cliParseAddress_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, LinkPlacement.isUndefWeakTarget, memrchrSym,
                  serviceIdParseSym, VerifiedLibraries.RustStd.rustNoAllocShimSym,
                  VerifiedLibraries.RustStd.rustAllocSym])))
        (fun xs hxs => by
          rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hxs
          dsimp only [gprPre, regsOfGpr, specInit, List.map]
          refine Entails.trans (by
            have hsw : (ptsTo sretPtr .full initBs ∗ (⌜x0 = sretPtr ∧ x1 = strPtr ∧
              x2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ optAllocPhysCost allocLen ≤ physAvail ∧
              optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗ ptsTo strPtr dqStr bs ∗
              m.Heap physAvail slotsAvail)) ⊢
              (⌜x0 = sretPtr ∧ x1 = strPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
                bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
                optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
               ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail) := by
              sep_perm
            exact AtomSep.sepConj_mono_right ctx hsw) ?_
          refine entails_pull_pure fun ⟨hx0, hx1, hx2, hbs63, hsret32, hstrBnd, hphys, hslots⟩ => ?_
          subst x0 x1 x2
          have hbs64 : bs.length < 2 ^ 64 := by omega
          prog_inline; intro ab _
          have hAllocas : cliParseAddress_l2.allocas = [{ size := 32, align := 16 }] := rfl
          have hMidAlloc : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddress_l2.allocas ab =
              (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ AtomSep.emp) := by
            rw [hAllocas]; rfl
          change ((ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail) ∗
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddress_l2.allocas ab) ⊢ _
          rw [hMidAlloc]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
            (ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗
              ptsToUninit (ab 0) 32)) ?_
          refine pure_sepConj_elim_left fun hab0 => ?_
          let retPost : List Val → SepProp := fun rets =>
            |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddress_l2.allocas ab ∗
              matchGprList 0 rets (gprPost specInit [sretPtr, strPtr, BitVec.ofNat 64 bs.length]))
          -- Shared `None` exit (`B27`): writes `-1` to `sretPtr`, reclaims `ab 0`, returns `[]`.
          have hB27 : parseCliAddress uuidTryParse bs = none →
              (ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗
                |==> ptsToUninit (ab 0) 32) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased
                (Arm64ExtCallee.progOf 100 0 cliParseAddress_l2 (FrameChunksAbLayout cliParseAddress_hints.frameSize cliParseAddress_hints.chunks))
                (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
                (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                { tlsBase := 0#64 } cliParseAddress_l2 ab retPost retPost
                (fun o _ => onExit o) 27 [Val.int .w64 sretPtr] := by
            intro hnone
            refine Entails.trans (by sep_perm : _ ⊢ (ptsTo sretPtr .full initBs ∗
              ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail) ∗ |==> ptsToUninit (ab 0) 32) ?_
            refine Entails.trans (bupd_frame_l _ _) ?_
            refine Entails.trans (bupd_mono ?_) bupd_elim_wpBlock_27
            rw [ptsTo_split_prefix_len hinit (by omega : 8 ≤ 32) (by omega)]
            obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr)
              (show (initBs.take 8).length = 8 by simp [hinit])
            rw [hw0]
            prog_steps_block
            dsimp only [retPost]; rw [hMidAlloc]
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [matchGprList, gprPost, regsOfGpr, specInit, CliOptAddressOwn, allocLen,
              cliAddressAllocLen, Val.encodeLE, ptsToU64, Protocol.DefsLayout.vecNoneNicheWord]
            rw [hnone]
            simp only [optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.sub_zero]
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
              (pure_sepConj_intro_left hab0 (Entails.refl _)))
            refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
              (AtomSep.sepConj_mono_left _ (sepExists_intro _ (initBs.drop 8))))
            refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
              (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret32, by simp [hinit]⟩ (Entails.refl _))))
            sep_perm
          -- Step `B0` -> `B2`, call `memrchr(0x2e, strPtr, bs.length)`.
          prog_steps_block
          prog_steps_block
          prog_ext_call! => (mrTag, mrIdx)
          dsimp only [gprPost, regsOfGpr, memrchrSpec]
          rw [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun hmr => ?_
          have hneedle : (0x2e#64 : BitVec 64).truncate 8 = 0x2e#8 := rfl
          rw [hneedle] at hmr
          cases hfind : findLastByte bs 0x2e#8 with
          | none =>
            rw [hfind] at hmr; subst hmr
            prog_steps_block
            have hnone : parseCliAddress uuidTryParse bs = none := by
              unfold parseCliAddress; rw [hfind]
            refine Entails.trans ?_ (hB27 hnone)
            refine Entails.trans (by sep_perm : _ ⊢ (ptsTo sretPtr .full initBs ∗
              ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail) ∗ ptsToUninit (ab 0) 32) ?_
            exact Entails.trans (AtomSep.sepConj_mono_right _ (bupd_intro _)) (by sep_perm)
          | some idx =>
            rw [hfind] at hmr
            obtain ⟨htag, hidx⟩ := hmr; subst htag; subst hidx
            obtain ⟨hidx_lt, hbs_idx, _⟩ := findLastByte_some_props hfind
            have hidx64 : idx < 2 ^ 64 := by omega
            have hname_eq : nameBs = bs.take idx := by simp only [nameBs, hfind]
            prog_steps_block
            -- `B3`: check `idx ≥ bs.length` (false since `idx < bs.length`).
            prog_steps_block
            prog_branch_false by
              simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64,
                Nat.mod_eq_of_lt hbs64, decide_eq_false_iff_not]; omega
            -- `B4`: load `bs[idx]` at `strPtr + idx`, check `≠ 0x2e` (false).
            have hsplit_idx : bs = bs.take idx ++ [bs[idx]'hidx_lt] ++ bs.drop (idx + 1) :=
              slice_split_at_byte hidx_lt
            have hlen_take : (bs.take idx).length = idx := List.length_take_of_le (by omega)
            have hpts_split : ptsTo strPtr dqStr bs =
                (ptsTo strPtr dqStr (bs.take idx) ∗
                 ptsToU8 (strPtr + BitVec.ofNat 64 idx) dqStr (bs[idx]'hidx_lt) ∗
                 ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))) := by
              conv_lhs => rw [hsplit_idx]
              rw [ptsTo_append (by simp; omega), ptsTo_append (by simp [hlen_take]; omega),
                List.length_append, hlen_take, List.length_singleton,
                show ptsTo (strPtr + BitVec.ofNat 64 idx) dqStr [bs[idx]'hidx_lt] =
                  ptsToU8 (strPtr + BitVec.ofNat 64 idx) dqStr (bs[idx]'hidx_lt) from rfl]
              exact AtomSep.sepConj_assoc _ _ _
            conv_lhs => rw [hpts_split]
            prog_steps_block
            prog_branch_false by rw [hbs_idx]; decide
            -- `B5`: split `ab 0` into `12 + 17 + 3`, call `serviceIdParse(strPtr, idx, ab 0 + 12)`.
            conv_lhs => rw [alloca32_split_12_17_3 (ab 0), ← hname_eq]
            prog_steps_block
            prog_ext_call! => _
            · dsimp only [sretPre, regsOfGpr, serviceIdParseAnySretSpec, List.reverse, List.reverseAux]
              refine ⟨rfl, by rw [hname_eq, hlen_take], by rw [hname_eq, hlen_take]; omega, ?_,
                by rw [hname_eq, hlen_take]; omega⟩
              rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
            dsimp only [sretPost, regsOfGpr, serviceIdParseAnySretSpec]
            conv_lhs => rw [hname_eq]
            cases hsid_res : serviceIdParse uuidTryParse (bs.take idx) with
            | none =>
              dsimp only [ServiceIdOptOwn]
              rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
              refine AtomSep.sepExists_elim fun tail16 => ?_
              rw [AtomSep.sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨_, htail16⟩ => ?_
              conv_lhs => rw [ptsTo_cons (by simp [htail16])]
              prog_steps_block
              have hnone : parseCliAddress uuidTryParse bs = none := by
                unfold parseCliAddress; simp only [hfind, hsid_res]
              refine Entails.trans ?_ (hB27 hnone)
              conv_lhs => rw [← ptsTo_cons (by simp [htail16])]
              refine Entails.trans (by sep_perm : _ ⊢ (ptsTo sretPtr .full initBs ∗
                (ptsTo strPtr dqStr (bs.take idx) ∗
                  ptsToU8 (strPtr + BitVec.ofNat 64 idx) dqStr (bs[idx]'hidx_lt) ∗
                  ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))) ∗
                m.Heap physAvail slotsAvail) ∗
                (ptsToUninit (ab 0) 12 ∗ ptsTo (ab 0 + 12#64) .full (2#8 :: tail16) ∗
                  ptsToUninit (ab 0 + 29#64) 3)) ?_
              conv_lhs => rw [← hpts_split]
              exact Entails.trans (AtomSep.sepConj_mono_right _ (alloca32_reclaim_17 (by simp [htail16])))
                (by sep_perm)
            | some sid =>
              dsimp only [ServiceIdOptOwn, ServiceIdAt]
              rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
              refine pure_sepConj_elim_left fun _ => ?_
              have hsid_len : (bs.take idx).length = 36 ∨ (bs.take idx).length = 40 :=
                serviceIdParse_some_len hsid_res
              have hidx_vals : idx = 36 ∨ idx = 40 := by rw [hlen_take] at hsid_len; exact hsid_len
              have hvec16 : sid.2.toList.length = 16 := sid.2.2
              conv_lhs => rw [ptsTo_cons (by simp [hvec16])]
              prog_steps_block
              prog_branch_false by simp only [kindByte_zext32_ne2]
              -- Reclaim `ab 0` immediately into `|==> ptsToUninit (ab 0) 32` and reassemble `bs`.
              conv_lhs => rw [← ptsTo_cons (by simp [hvec16])]
              refine Entails.trans (by sep_perm : _ ⊢ (ptsTo sretPtr .full initBs ∗
                (ptsTo strPtr dqStr (bs.take idx) ∗
                  ptsToU8 (strPtr + BitVec.ofNat 64 idx) dqStr (bs[idx]'hidx_lt) ∗
                  ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))) ∗
                m.Heap physAvail slotsAvail) ∗
                (ptsToUninit (ab 0) 12 ∗ ptsTo (ab 0 + 12#64) .full (kindByte sid.1 :: sid.2.toList) ∗
                  ptsToUninit (ab 0 + 29#64) 3)) ?_
              conv_lhs => rw [← hpts_split]
              refine Entails.trans (AtomSep.sepConj_mono_right _
                (alloca32_reclaim_17 (by simp [hvec16]))) ?_
              refine Entails.trans (by sep_perm : _ ⊢ ptsTo sretPtr .full initBs ∗
                ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗ |==> ptsToUninit (ab 0) 32) ?_
              -- Shared `B18` handler (`parseDecimalU8Digits 0 digits = some v` with `v < 256`).
              let suffix := bs.drop (idx + 1)
              have hB18 : ∀ v : Nat, v < 256 →
                  parseDeviceIdBytes suffix =
                    (if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none) →
                  (ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗
                    |==> ptsToUninit (ab 0) 32) ⊢
                  wpBlockTerm (progArch arm64V4Arch .erased
                    (Arm64ExtCallee.progOf 100 0 cliParseAddress_l2 (FrameChunksAbLayout cliParseAddress_hints.frameSize cliParseAddress_hints.chunks))
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } cliParseAddress_l2 ab retPost retPost
                    (fun o _ => onExit o) 18
                    [Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 idx),
                     Val.int .w64 strPtr, Val.int .w64 (BitVec.ofNat 64 v)] := by
                intro v hv hdev
                prog_steps_block
                have htr32 : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
                  apply BitVec.eq_of_toNat_eq; simp
                by_cases hrange : 1 ≤ v ∧ v ≤ 127
                · prog_branch_false by
                    rw [htr32, Bool.eq_false_iff, ne_eq, b18_sle0_iff hv, not_not]; exact hrange
                  have hdev_some : parseDeviceIdBytes suffix = some (BitVec.ofNat 8 v) := by
                    simpa [hrange] using hdev
                  have hparse_some : parseCliAddress uuidTryParse bs = some (bs.take idx, BitVec.ofNat 8 v) := by
                    unfold parseCliAddress; simp only [hfind, hsid_res]
                    change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                    rw [hdev_some]
                  have hallocLen_eq : allocLen = idx := by
                    simp only [allocLen, cliAddressAllocLen, hparse_some, hlen_take]
                  have hidx_ne0 : idx ≠ 0 := by omega
                  -- `B19`: `idx &&& 0x8000000000000000 = 0` -> `B28`.
                  prog_steps_block
                  prog_branch_true by
                    simp only [bv64_and_signbit_zero_of_lt63 (by omega : idx < 2 ^ 63), beq_self_eq_true]
                  -- `B28`: `idx == 0` -> false -> `B29`.
                  prog_steps_block
                  prog_branch_false by
                    simp only [beq_eq_false_iff_ne]
                    intro h0; have := congrArg BitVec.toNat h0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64] at this; simp at this; omega
                  -- `B29`: call `no_alloc_shim`, call `___rust_alloc(idx, 1)`, check `bufPtr == 0` (false).
                  prog_steps_block
                  prog_ext_call! => _
                  prog_steps_block
                  have hreq : (BitVec.ofNat 64 idx).toNat = idx := by
                    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hidx64
                  prog_ext_call! => bufPtr
                  · dsimp only [gprPre, regsOfGpr, rdlAllocSpec]
                    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [hreq, h1]
                    have hp_cost : mallocPhysCost idx ≤ physAvail := by
                      rw [hallocLen_eq] at hphys
                      simpa [optAllocPhysCost, hidx_ne0] using hphys
                    have hs_cost : mallocSlotsCost idx ≤ slotsAvail := by
                      rw [hallocLen_eq] at hslots
                      simpa [optAllocSlotsCost, hidx_ne0] using hslots
                    have hmax : idx ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; omega
                    exact ⟨by omega, hmax, by omega, by omega, hp_cost, hs_cost⟩
                  dsimp only [gprPost, regsOfGpr, rdlAllocSpec]
                  rw [AtomSep.sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hbuf_ne0, _, _, hbuf_bnd⟩ => ?_
                  rw [hreq] at hbuf_bnd
                  prog_steps_block
                  prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hbuf_ne0
                  -- `B30`: call `memcpy(bufPtr, strPtr, idx)` -> `B32`.
                  conv_lhs => rw [hpts_split, ← hname_eq]
                  prog_steps_block
                  prog_ext_call! => _mc
                  · dsimp only [gprPre, regsOfGpr, memcpyUninitSpec]
                    rw [hname_eq, hreq]
                    exact ⟨hlen_take, hbuf_bnd, by omega⟩
                  dsimp only [gprPost, regsOfGpr, memcpyUninitSpec]
                  conv_lhs => rw [hname_eq, hreq]
                  refine Entails.trans (by
                    have hdrop : (ptsTo bufPtr .full (bs.take idx) ∗ ptsTo strPtr dqStr (bs.take idx) ∗
                        ⌜_mc = bufPtr⌝) ⊢
                        (ptsTo bufPtr .full (bs.take idx) ∗ ptsTo strPtr dqStr (bs.take idx)) := by
                      sep_cancel
                    exact AtomSep.sepConj_mono_left _ hdrop) ?_
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsTo bufPtr .full (bs.take idx) ∗
                      (ptsTo strPtr dqStr (bs.take idx) ∗
                        ptsToU8 (strPtr + BitVec.ofNat 64 idx) dqStr (bs[idx]'hidx_lt) ∗
                        ptsTo (strPtr + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))) ∗
                      ptsTo sretPtr .full initBs ∗ m.Block bufPtr idx ∗
                      m.Heap (physAvail - mallocPhysCost idx) (slotsAvail - mallocSlotsCost idx)) ∗
                    |==> ptsToUninit (ab 0) 32) ?_
                  conv_lhs => rw [← hpts_split]
                  -- Split `sretPtr` 32B before `prog_steps_block` so `B30 -> B32 -> ret` completes in one step.
                  conv_lhs =>
                    rw [ptsTo_split_prefix_len hinit (by omega : 8 ≤ 32) (by omega),
                        ptsTo_split_prefix_len (show (initBs.drop 8).length = 24 by simp [hinit]) (by omega : 8 ≤ 24) (by omega),
                        ptsTo_split_prefix_len (show ((initBs.drop 8).drop 8).length = 16 by simp [hinit]) (by omega : 8 ≤ 16) (by omega),
                        ptsTo_split_prefix_len (show (((initBs.drop 8).drop 8).drop 8).length = 8 by simp [hinit]) (by omega : 1 ≤ 8) (by omega)]
                  have ha16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_omega
                  have ha24 : sretPtr + 16#64 + 8#64 = sretPtr + 24#64 := by bv_omega
                  have ha25 : sretPtr + 24#64 + 1#64 = sretPtr + 25#64 := by bv_omega
                  conv_lhs => rw [ha16, ha24, ha25]
                  obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr)
                    (show (initBs.take 8).length = 8 by simp [hinit])
                  obtain ⟨w1, hw1⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr + 8#64)
                    (show ((initBs.drop 8).take 8).length = 8 by simp [hinit])
                  obtain ⟨w2, hw2⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr + 16#64)
                    (show (((initBs.drop 8).drop 8).take 8).length = 8 by simp [hinit])
                  obtain ⟨b24, hb24⟩ := ptsTo_eq_ptsToU8_of_len1 (addr := sretPtr + 24#64)
                    (show ((((initBs.drop 8).drop 8).drop 8).take 1).length = 1 by simp [hinit])
                  conv_lhs => rw [hw0, hw1, hw2, hb24]
                  prog_steps_block
                  dsimp only [retPost]; rw [hMidAlloc]
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsTo (sretPtr + 24#64) .full (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (BitVec.ofNat 64 v)))) ∗
                     ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
                     ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 bufPtr)) ∗
                     ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
                     ptsTo bufPtr .full (bs.take idx) ∗ ptsTo strPtr dqStr bs ∗
                     ptsTo (sretPtr + 25#64) .full ((((initBs.drop 8).drop 8).drop 8).drop 1) ∗
                     m.Block bufPtr idx ∗
                     m.Heap (physAvail - mallocPhysCost idx) (slotsAvail - mallocSlotsCost idx)) ∗
                    |==> ptsToUninit (ab 0) 32) ?_
                  refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
                  dsimp only [matchGprList, gprPost, regsOfGpr, specInit, CliOptAddressOwn, CliAddressOwn,
                    RustVecU8Own, allocLen, cliAddressAllocLen, Val.encodeLE, ptsToU64, ptsToU8]
                  rw [hparse_some]
                  simp only [optAllocPhysCost, optAllocSlotsCost, hlen_take, hidx_ne0, ↓reduceIte]
                  have hv8 : (BitVec.ofNat 64 v).truncate 8 = BitVec.ofNat 8 v := by
                    apply BitVec.eq_of_toNat_eq
                    simp [Nat.mod_eq_of_lt hv]
                  rw [hv8]
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
                    (pure_sepConj_intro_left hab0 (Entails.refl _)))
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
                    (AtomSep.sepConj_mono_left _
                      (sepExists_intro _ ((((initBs.drop 8).drop 8).drop 8).drop 1))))
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
                    (AtomSep.sepConj_mono_left _
                      (pure_sepConj_intro_left ⟨hsret32, by simp [hinit]⟩ (Entails.refl _))))
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
                    (AtomSep.sepConj_mono_left _
                      (AtomSep.sepConj_mono_left _ (sepExists_intro _ idx))))
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
                    (AtomSep.sepConj_mono_left _
                      (AtomSep.sepConj_mono_left _ (sepExists_intro _ bufPtr))))
                  simp only [hidx_ne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
                  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
                    (AtomSep.sepConj_mono_left _
                      (AtomSep.sepConj_mono_left _
                        (pure_sepConj_intro_left ⟨by omega, Nat.le_refl _, by omega, hbuf_ne0, hbuf_bnd⟩
                          (Entails.refl _)))))
                  sep_perm
                · prog_branch_true by
                    rw [htr32, b18_sle0_iff hv]; exact hrange
                  have hnone : parseCliAddress uuidTryParse bs = none := by
                    unfold parseCliAddress; simp only [hfind, hsid_res]
                    change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                    have hdev_none : parseDeviceIdBytes suffix = none := by simpa [hrange] using hdev
                    rw [hdev_none]
                  exact hB27 hnone
              -- Shared `B23` decimal loop over any remaining suffix `rem` (`bs = pfx ++ rem`).
              have hB23 : ∀ (rem pfx : List (BitVec 8)) (acc : Nat),
                  bs = pfx ++ rem → acc < 256 →
                  parseDeviceIdBytes suffix =
                    (match parseDecimalU8Digits acc rem with
                     | none => none
                     | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none) →
                  (ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗
                    |==> ptsToUninit (ab 0) 32) ⊢
                  wpBlockTerm (progArch arm64V4Arch .erased
                    (Arm64ExtCallee.progOf 100 0 cliParseAddress_l2 (FrameChunksAbLayout cliParseAddress_hints.frameSize cliParseAddress_hints.chunks))
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } cliParseAddress_l2 ab retPost retPost
                    (fun o _ => onExit o) 23
                    [Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 idx),
                     Val.int .w64 strPtr, Val.int .w64 (strPtr + BitVec.ofNat 64 pfx.length),
                     Val.int .w64 (BitVec.ofNat 64 rem.length), Val.int .w64 (BitVec.ofNat 64 acc)] := by
                intro rem
                induction rem with
                | nil =>
                  intro pfx acc _ hacc hdev
                  prog_steps_block
                  exact hB18 acc hacc (by simpa [parseDecimalU8Digits] using hdev)
                | cons b rem' ih =>
                  intro pfx acc hbs_eq hacc hdev
                  have hlen_sum : pfx.length + (1 + rem'.length) = bs.length := by
                    have := congrArg List.length hbs_eq; simp at this; omega
                  have hrem_ne0 : BitVec.ofNat 64 (b :: rem').length ≠ 0#64 := by
                    intro h0; have := congrArg BitVec.toNat h0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp; omega)] at this; simp at this
                  prog_steps_block
                  prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hrem_ne0
                  -- `B24`: compute `acc * 10`, check overflow `(acc * 10 &&& 0xf00) ≠ 0`.
                  prog_steps_block
                  rw [b24_acc10_eq hacc]
                  by_cases hovf10 : 256 ≤ acc * 10
                  · prog_branch_true by rw [b24_ovf_iff hacc]; exact hovf10
                    have hnone : parseCliAddress uuidTryParse bs = none := by
                      unfold parseCliAddress; simp only [hfind, hsid_res]
                      change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                      rw [hdev, parseDecimalU8Digits_step_ovf rem' rfl (by omega)]
                    exact hB27 hnone
                  · prog_branch_false by rw [Bool.eq_false_iff, ne_eq, b24_ovf_iff hacc]; exact hovf10
                    -- `B25`: load `b` at `strPtr + pfx.length`, check `(b - 0x30) > 9`.
                    have hpts_b : ptsTo strPtr dqStr bs =
                        (ptsTo strPtr dqStr pfx ∗
                         ptsToU8 (strPtr + BitVec.ofNat 64 pfx.length) dqStr b ∗
                         ptsTo (strPtr + BitVec.ofNat 64 (pfx.length + 1)) dqStr rem') := by
                      conv_lhs => rw [hbs_eq]
                      rw [ptsTo_append (by simp; omega),
                          ptsTo_cons (by simp; omega)]
                      have hadd : strPtr + BitVec.ofNat 64 pfx.length + 1#64 =
                          strPtr + BitVec.ofNat 64 (pfx.length + 1) := by bv_omega
                      rw [hadd]
                    conv_lhs => rw [hpts_b]
                    prog_steps_block
                    by_cases hgt9 : 9 < (b - 0x30#8).toNat
                    · prog_branch_true by rw [zext32_sub48_ult9_iff]; exact hgt9
                      conv_lhs => rw [← hpts_b]
                      have hnone : parseCliAddress uuidTryParse bs = none := by
                        unfold parseCliAddress; simp only [hfind, hsid_res]
                        change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                        rw [hdev, parseDecimalU8Digits_gt9 acc rem' hgt9]
                      exact hB27 hnone
                    · prog_branch_false by rw [Bool.eq_false_iff, ne_eq, zext32_sub48_ult9_iff]; exact hgt9
                      conv_lhs => rw [← hpts_b]
                      -- `B26`: `acc10 + d`, check `< 256`, loop to `B23`.
                      rw [zext64_ofNat32 (by omega : acc * 10 < 2 ^ 32), zext64_sub48_eq hgt9]
                      prog_steps_block
                      set d := (b - 0x30#8).toNat with hd_def
                      have hsum_eq := b26_sum_eq (acc10 := acc * 10) (d := d) (by omega) (by omega)
                      rw [hsum_eq]
                      by_cases hlt256 : acc * 10 + d < 256
                      · prog_branch_true by
                          rw [b26_ovf_iff (by omega : acc * 10 + d < 512)]; exact hlt256
                        have hp_next : strPtr + BitVec.ofNat 64 pfx.length + 1#64 =
                            strPtr + BitVec.ofNat 64 (pfx ++ [b]).length := by
                          simp only [List.length_append, List.length_singleton]; bv_omega
                        have hlen_next : BitVec.ofNat 64 (b :: rem').length - 1#64 =
                            BitVec.ofNat 64 rem'.length := by
                          simp only [List.length_cons]; bv_omega
                        rw [hp_next, hlen_next, zext64_ofNat32 (by omega : acc * 10 + d < 2 ^ 32)]
                        exact ih (pfx ++ [b]) (acc * 10 + d) (by simpa [List.append_assoc] using hbs_eq) hlt256
                          (by rw [hdev, parseDecimalU8Digits_step_ok rem' hd_def.symm (by omega) hlt256])
                      · prog_branch_false by
                          rw [Bool.eq_false_iff, ne_eq, b26_ovf_iff (by omega : acc * 10 + d < 512)]
                          exact hlt256
                        have hnone : parseCliAddress uuidTryParse bs = none := by
                          unfold parseCliAddress; simp only [hfind, hsid_res]
                          change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                          rw [hdev, parseDecimalU8Digits_step_ovf rem' hd_def.symm (by omega)]
                        exact hB27 hnone
              -- Shared `B12` handler (entered from `B10` when `suffix = [b0]` with `b0 ∉ {'+', '-'}`,
              -- and from `B11` when `suffix = b0 :: b1 :: rest'`).
              have hB12 : ∀ (b0 : BitVec 8) (tail : List (BitVec 8)),
                  suffix = b0 :: tail →
                  (tail = [] → b0 ≠ 0x2b#8 ∧ b0 ≠ 0x2d#8) →
                  (ptsTo sretPtr .full initBs ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail ∗
                    |==> ptsToUninit (ab 0) 32) ⊢
                  wpBlockTerm (progArch arm64V4Arch .erased
                    (Arm64ExtCallee.progOf 100 0 cliParseAddress_l2 (FrameChunksAbLayout cliParseAddress_hints.frameSize cliParseAddress_hints.chunks))
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr addressAtom.id) callees extraSym)
                    { tlsBase := 0#64 } cliParseAddress_l2 ab retPost retPost
                    (fun o _ => onExit o) 12
                    [Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 idx),
                     Val.int .w64 strPtr, Val.int .w64 (BitVec.ofNat 64 (b0 :: tail).length),
                     Val.int .w64 (BitVec.zeroExtend 64 b0),
                     Val.int .w64 (strPtr + BitVec.ofNat 64 (idx + 1))] := by
                intro b0 tail hsuf h1_ok
                have hbs_suf : bs = bs.take (idx + 1) ++ (b0 :: tail) := by
                  rw [← hsuf]; exact (List.take_append_drop (idx + 1) bs).symm
                have hlen_take1 : (bs.take (idx + 1)).length = idx + 1 :=
                  List.length_take_of_le (by omega)
                have hlen_suf : (b0 :: tail).length = bs.length - (idx + 1) := by
                  rw [← hsuf]; simp [suffix]
                have hdev_digits : parseDeviceIdBytes suffix =
                    match parseDecimalU8Digits 0 (if b0 = 0x2b#8 then tail else b0 :: tail) with
                    | none => none
                    | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none := by
                  rw [hsuf]
                  cases tail with
                  | nil =>
                    obtain ⟨h43, h45⟩ := h1_ok rfl
                    simp only [h43, ↓reduceIte]
                    exact parseDeviceIdBytes_one h43 h45
                  | cons b1 rest' =>
                    exact parseDeviceIdBytes_cons2 b0 b1 rest'
                let digits := if b0 = 0x2b#8 then tail else b0 :: tail
                let pfxD := if b0 = 0x2b#8 then bs.take (idx + 1) ++ [b0] else bs.take (idx + 1)
                have hbs_dig : bs = pfxD ++ digits := by
                  by_cases hb : b0 = 0x2b#8
                  · simp only [pfxD, digits, hb, ↓reduceIte, List.append_assoc, List.singleton_append]
                    rw [← hb]; exact hbs_suf
                  · simp only [pfxD, digits, hb, ↓reduceIte]; exact hbs_suf
                have hpfxD_len : pfxD.length = if b0 = 0x2b#8 then idx + 2 else idx + 1 := by
                  by_cases hb : b0 = 0x2b#8 <;> simp [pfxD, hb, hlen_take1]
                have hdig_pos : 1 ≤ digits.length := by
                  by_cases hb : b0 = 0x2b#8
                  · simp only [digits, hb, ↓reduceIte]
                    cases tail with
                    | nil => exfalso; exact (h1_ok rfl).1 hb
                    | cons _ _ => simp
                  · simp [digits, hb]
                have hdig_lt64 : digits.length < 2 ^ 64 := by
                  have := congrArg List.length hbs_dig; simp at this; omega
                have htr_b0 : (BitVec.zeroExtend 64 b0).truncate 32 = BitVec.zeroExtend 32 b0 := by
                  apply BitVec.eq_of_toNat_eq; simp
                prog_steps_block
                rw [htr_b0]
                have hsel_len : BitVec.ofNat 64 (b0 :: tail).length -
                    BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 b0 != 0x2b#32) then 0#32 else 1#32) =
                    BitVec.ofNat 64 digits.length := by
                  by_cases hb : b0 = 0x2b#8
                  · simp only [digits, hb, List.length_cons, ↓reduceIte]
                    change BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length
                    bv_omega
                  · have ht : (BitVec.zeroExtend 32 b0 != 0x2b#32) = true := (zext32_bne43_iff b0).mpr hb
                    simp only [ht, ↓reduceIte, digits, hb]
                    change BitVec.ofNat 64 (b0 :: tail).length - 0#64 = BitVec.ofNat 64 (b0 :: tail).length
                    bv_omega
                have hsel_ptr : (if (BitVec.zeroExtend 32 b0 != 0x2b#32) then
                    strPtr + BitVec.ofNat 64 (idx + 1)
                    else strPtr + BitVec.ofNat 64 (idx + 1) + 1#64) =
                    strPtr + BitVec.ofNat 64 pfxD.length := by
                  by_cases hb : b0 = 0x2b#8
                  · simp only [hpfxD_len, hb, ↓reduceIte]
                    change strPtr + BitVec.ofNat 64 (idx + 1) + 1#64 = strPtr + BitVec.ofNat 64 (idx + 2)
                    bv_omega
                  · have ht : (BitVec.zeroExtend 32 b0 != 0x2b#32) = true := (zext32_bne43_iff b0).mpr hb
                    simp only [ht, ↓reduceIte, hpfxD_len, hb]
                rw [hsel_len, hsel_ptr]
                by_cases hge3 : 3 ≤ digits.length
                · -- `digLen ≥ 3` -> `B22` -> `B23`.
                  prog_branch_true by
                    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdig_lt64,
                      decide_eq_true_eq]; omega
                  prog_steps_block
                  exact hB23 digits pfxD 0 hbs_dig (by omega) hdev_digits
                · -- `digLen < 3` (`digits = [c0]` or `[c0, c1]`) -> `B13..B17`.
                  prog_branch_false by
                    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdig_lt64,
                      decide_eq_false_iff_not]; omega
                  have hdig_ne0 : BitVec.ofNat 64 digits.length ≠ 0#64 := by
                    intro h0; have := congrArg BitVec.toNat h0
                    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdig_lt64] at this; omega
                  -- `B13`: `digLen == 0` -> false -> `B14`.
                  prog_steps_block
                  prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hdig_ne0
                  -- Case split on `digits = [c0]` vs `digits = [c0, c1]`.
                  have hdev_d : parseDeviceIdBytes suffix =
                      match parseDecimalU8Digits 0 digits with
                      | none => none
                      | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none := hdev_digits
                  match hdig_eq : digits with
                  | [] => simp at hdig_pos
                  | [c0] =>
                    have hpts_c0 : ptsTo strPtr dqStr bs =
                        (ptsTo strPtr dqStr pfxD ∗
                         ptsToU8 (strPtr + BitVec.ofNat 64 pfxD.length) dqStr c0) := by
                      conv_lhs => rw [hbs_dig]
                      rw [ptsTo_append (by have := congrArg List.length hbs_dig; simp at this; omega)]
                      rfl
                    conv_lhs => rw [hpts_c0]
                    prog_steps_block
                    by_cases hgt0 : 9 < (c0 - 0x30#8).toNat
                    · prog_branch_true by rw [zext32_sub48_ult9_iff]; exact hgt0
                      conv_lhs => rw [← hpts_c0]
                      have hnone : parseCliAddress uuidTryParse bs = none := by
                        unfold parseCliAddress; simp only [hfind, hsid_res]
                        change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                        rw [hdev_d, parseDecimalU8Digits_gt9 0 [] hgt0]
                      exact hB27 hnone
                    · prog_branch_false by rw [Bool.eq_false_iff, ne_eq, zext32_sub48_ult9_iff]; exact hgt0
                      conv_lhs => rw [← hpts_c0]
                      rw [zext64_sub48_eq hgt0]
                      -- `B15`: `digLen == 1` -> true -> `B18`.
                      prog_steps_block
                      set d0 := (c0 - 0x30#8).toNat with hd0_def
                      exact hB18 d0 (by omega) (by
                        rw [hdev_d, parseDecimalU8Digits_step_ok [] hd0_def.symm (by omega) (by omega)]
                        simp [parseDecimalU8Digits])
                  | [c0, c1] =>
                    have hpts_c01 : ptsTo strPtr dqStr bs =
                        (ptsTo strPtr dqStr pfxD ∗
                         ptsToU8 (strPtr + BitVec.ofNat 64 pfxD.length) dqStr c0 ∗
                         ptsToU8 (strPtr + BitVec.ofNat 64 pfxD.length + 1#64) dqStr c1) := by
                      conv_lhs => rw [hbs_dig]
                      rw [ptsTo_append (by have := congrArg List.length hbs_dig; simp at this; omega),
                          ptsTo_cons (by simp)]
                      rfl
                    conv_lhs => rw [hpts_c01]
                    prog_steps_block
                    by_cases hgt0 : 9 < (c0 - 0x30#8).toNat
                    · prog_branch_true by rw [zext32_sub48_ult9_iff]; exact hgt0
                      conv_lhs => rw [← hpts_c01]
                      have hnone : parseCliAddress uuidTryParse bs = none := by
                        unfold parseCliAddress; simp only [hfind, hsid_res]
                        change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                        rw [hdev_d, parseDecimalU8Digits_gt9 0 [c1] hgt0]
                      exact hB27 hnone
                    · prog_branch_false by rw [Bool.eq_false_iff, ne_eq, zext32_sub48_ult9_iff]; exact hgt0
                      rw [zext64_sub48_eq hgt0]
                      -- `B15`: `digLen == 1` -> false -> `B16`.
                      prog_steps_block
                      -- `B16`: load `c1`, check `(c1 - 0x30) > 9`.
                      prog_steps_block
                      set d0 := (c0 - 0x30#8).toNat with hd0_def
                      by_cases hgt1 : 9 < (c1 - 0x30#8).toNat
                      · prog_branch_true by rw [zext32_sub48_ult9_iff]; exact hgt1
                        conv_lhs => rw [← hpts_c01]
                        have hnone : parseCliAddress uuidTryParse bs = none := by
                          unfold parseCliAddress; simp only [hfind, hsid_res]
                          change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                          rw [hdev_d, parseDecimalU8Digits_step_ok [c1] hd0_def.symm (by omega) (by omega)]
                          simp only [Nat.zero_mul, Nat.zero_add]
                          rw [parseDecimalU8Digits_gt9 d0 [] hgt1]
                        exact hB27 hnone
                      · prog_branch_false by rw [Bool.eq_false_iff, ne_eq, zext32_sub48_ult9_iff]; exact hgt1
                        conv_lhs => rw [← hpts_c01]
                        rw [zext64_sub48_eq hgt1]
                        -- `B17`: `d1 + d0 * 10` -> `B18`.
                        prog_steps_block
                        set d1 := (c1 - 0x30#8).toNat with hd1_def
                        have hv_eq : BitVec.zeroExtend 64
                            ((BitVec.ofNat 64 d1).truncate 32 + (BitVec.ofNat 64 d0).truncate 32 * 10#32) =
                            BitVec.ofNat 64 (d0 * 10 + d1) := by
                          apply BitVec.eq_of_toNat_eq
                          have h10 : 10 % 2 ^ 32 = 10 := by decide
                          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
                            BitVec.toNat_ofNat, h10]
                          rw [Nat.mod_eq_of_lt (by omega : d0 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : d0 < 2 ^ 32),
                              Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 32),
                              Nat.mod_eq_of_lt (by omega : d0 * 10 < 2 ^ 32),
                              Nat.mod_eq_of_lt (by omega : d1 + d0 * 10 < 2 ^ 32),
                              Nat.mod_eq_of_lt (by omega : d1 + d0 * 10 < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : d0 * 10 + d1 < 2 ^ 64)]
                          omega
                        rw [hv_eq]
                        exact hB18 (d0 * 10 + d1) (by omega) (by
                          rw [hdev_d, parseDecimalU8Digits_step_ok [c1] hd0_def.symm (by omega) (by omega)]
                          simp only [Nat.zero_mul, Nat.zero_add]
                          rw [parseDecimalU8Digits_step_ok [] hd1_def.symm (by omega) (by omega)]
                          simp [parseDecimalU8Digits])
                  | _ :: _ :: _ :: _ => simp at hge3
              -- `B6`: compute `remLen = bs.length - (idx + 1)`, check `bs.length == idx + 1`.
              prog_steps_block
              have hrem_eq : BitVec.ofNat 64 bs.length - (BitVec.ofNat 64 idx + 1#64) =
                  BitVec.ofNat 64 suffix.length := by
                have hsl : suffix.length = bs.length - (idx + 1) := by simp [suffix]
                rw [hsl]; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hbs64, Nat.mod_eq_of_lt hidx64]
                have : (idx + 1) % 2 ^ 64 = idx + 1 := Nat.mod_eq_of_lt (by omega)
                rw [this]; omega
              have hptr_eq : strPtr + (BitVec.ofNat 64 idx + 1#64) =
                  strPtr + BitVec.ofNat 64 (idx + 1) := by bv_omega
              cases hsuf : suffix with
              | nil =>
                have hlen_eq : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 idx + 1#64 := by
                  have hsl : bs.length - (idx + 1) = 0 := by
                    have := congrArg List.length hsuf; simp [suffix] at this; exact this
                  have hbl : bs.length = idx + 1 := by omega
                  rw [hbl]; bv_omega
                prog_branch_true by simp only [hlen_eq, beq_self_eq_true]
                have hnone : parseCliAddress uuidTryParse bs = none := by
                  unfold parseCliAddress; simp only [hfind, hsid_res]
                  change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                  rw [hsuf]; rfl
                exact hB27 hnone
              | cons b0 tail =>
                have hlen_suf_pos : (b0 :: tail).length = bs.length - (idx + 1) := by
                  rw [← hsuf]; simp [suffix]
                have hlen_ne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 idx + 1#64 := by
                  intro h0; have := congrArg BitVec.toNat h0
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs64,
                    Nat.mod_eq_of_lt hidx64] at this
                  have h1 : (idx + 1 % 2 ^ 64) % 2 ^ 64 = idx + 1 := by omega
                  rw [h1] at this; simp at hlen_suf_pos; omega
                prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hlen_ne
                -- `B7`: check `remLen ≠ 1` (`tail = []` vs `tail = b1 :: rest'`).
                rw [hrem_eq, hsuf]
                prog_steps_block
                rw [hptr_eq]
                have hpts_b0 : ptsTo strPtr dqStr bs =
                    (ptsTo strPtr dqStr (bs.take (idx + 1)) ∗
                     ptsToU8 (strPtr + BitVec.ofNat 64 (idx + 1)) dqStr b0 ∗
                     ptsTo (strPtr + BitVec.ofNat 64 (idx + 2)) dqStr tail) := by
                  have h1 : bs = bs.take (idx + 1) ++ (b0 :: tail) := by
                    rw [← hsuf]; exact (List.take_append_drop (idx + 1) bs).symm
                  have htl : (bs.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
                  conv_lhs => rw [h1]
                  rw [ptsTo_append (by simp at hlen_suf_pos; simp [htl]; omega), htl,
                      ptsTo_cons (by simp at hlen_suf_pos; omega)]
                  have ha2 : strPtr + BitVec.ofNat 64 (idx + 1) + 1#64 =
                      strPtr + BitVec.ofNat 64 (idx + 2) := by bv_omega
                  rw [ha2]
                cases tail with
                | nil =>
                  -- `suffix = [b0]` -> `B8` -> `B9` -> `B10` -> `B12`.
                  prog_branch_false by simp
                  conv_lhs => rw [hpts_b0]
                  prog_steps_block
                  by_cases hb43 : b0 = 0x2b#8
                  · prog_branch_true by subst hb43; decide
                    conv_lhs => rw [← hpts_b0]
                    have hnone : parseCliAddress uuidTryParse bs = none := by
                      unfold parseCliAddress; simp only [hfind, hsid_res]
                      change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                      rw [hsuf, hb43]; rfl
                    exact hB27 hnone
                  · prog_branch_false by
                      simp only [beq_eq_false_iff_ne]
                      intro h; exact hb43 (by bv_omega)
                    conv_lhs => rw [← hpts_b0]
                    -- `B9`: check `b0 == 0x2d`.
                    prog_steps_block
                    by_cases hb45 : b0 = 0x2d#8
                    · prog_branch_true by subst hb45; decide
                      have hnone : parseCliAddress uuidTryParse bs = none := by
                        unfold parseCliAddress; simp only [hfind, hsid_res]
                        change (match parseDeviceIdBytes suffix with | none => none | some devId => some (bs.take idx, devId)) = _
                        rw [hsuf, hb45]; rfl
                      exact hB27 hnone
                    · prog_branch_false by
                        simp only [beq_eq_false_iff_ne]
                        intro h; exact hb45 (by bv_omega)
                      -- `B10` -> `B12`.
                      prog_steps_block
                      exact hB12 b0 [] hsuf (fun _ => ⟨hb43, hb45⟩)
                | cons b1 rest' =>
                  -- `suffix = b0 :: b1 :: rest'` (`remLen ≥ 2`) -> `B11` -> `B12`.
                  have hne1 : BitVec.ofNat 64 (b0 :: b1 :: rest').length ≠ 1#64 := by
                    intro h1; have := congrArg BitVec.toNat h1
                    have hlt : (b0 :: b1 :: rest').length < 2 ^ 64 := by
                      have : (b0 :: b1 :: rest').length = bs.length - (idx + 1) := by
                        rw [← hsuf]; simp [suffix]
                      omega
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
                  prog_branch_true by simp only [bne_iff_ne]; exact hne1
                  conv_lhs => rw [hpts_b0]
                  prog_steps_block
                  conv_lhs => rw [← hpts_b0]
                  exact hB12 b0 (b1 :: rest') hsuf (fun h => by cases h))
        (hStack := by
          dsimp only [specInit]
          have hm : Nat.max 1104 m.mallocStackNeed ≤ 1104 + m.mallocStackNeed :=
            Nat.max_le.mpr ⟨Nat.le_add_right 1104 _, Nat.le_add_left _ 1104⟩
          exact Nat.le_trans (Nat.add_le_add_left hm 96) (Nat.le_of_eq (Nat.add_assoc 96 1104 _).symm))
        (hNodup := by
          dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
        (hSelfNotIn := by
          dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide))
  refine AbiCallOk.conseq
    (spec :=
      { stackNeed := 1200 + m.mallocStackNeed
        pre := fun rb => ptsToUninit sretPtr 32 ∗
          ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
            bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
            optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
          ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail
        post := fun _ _ =>
          CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
          ptsTo strPtr dqStr bs ∗
          m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen) })
    (Nat.le_refl _) (fun rb => by dsimp only [cliAddressSpec]; sep_perm)
    (fun _ _ => Entails.rfl) hMain

end LibsignalBinary.Proofs.Cli.ParseFmt
