/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add bupd_intro sepExists_intro pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 memrchrSym memrchrSpec memrchrSpec_frameX16
  memrchrSpec_frameX30 memrchr_sym_ok rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom)
open VerifiedLibraries.RustStd.Pure (findLastByte findLastByte_some_props)
open CryptoVerification.LibsignalTripleRatchetRepr (kindByte pniPrefix pniPrefix_word tryParseHyphenated serviceIdParse uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ServiceIdAt)
open LibsignalBinary.Proofs.Cli.IoDefs (reaches_inspect_regs)
open LibsignalBinary.Proofs.Cli.ParseDefs (parseDecimalU8Digits parseDeviceIdBytes parseCliAddress
  CliAddressOwn CliOptAddressOwn ServiceIdOptOwn serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (bit63_false_of_lt_pow63 ofNat64_ne_zero reaches_mat_uninit
  reaches_pull_pure_4 ptsToU64_pair_eq readSlice_leBytes64_pair readSlice_8_leBytes64_pair
  word64_leBytes64 le128_w128_pair le128_append64)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (exists_eq_of_ne SavedHigh Saved25 saved25_of_cs sp96_sret17_bnd)
open LibsignalBinary.Generated.Cli (rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memrchrSpec_frameX16 memrchrSpec_frameX30
  serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30 readSlice_leBytes64_pair
  readSlice_8_leBytes64_pair word64_leBytes64 le128_w128_pair le128_append64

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

theorem cliAddressSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (cliAddressSpec m sretPtr strPtr dq bs pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cliAddressSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (cliAddressSpec m sretPtr strPtr dq bs pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    (BitVec.zeroExtend 32 (kindByte pni) == BitVec.truncate 32 2#64) = false := by cases pni <;> decide

private theorem slice_split_at_byte {bs : List (BitVec 8)} {idx : Nat} (hlt : idx < bs.length) :
    bs = bs.take idx ++ [bs[idx]'hlt] ++ bs.drop (idx + 1) := by
  conv_lhs => rw [← List.take_append_drop idx bs]
  rw [List.drop_eq_getElem_cons hlt, List.append_assoc]; rfl

private theorem zext32_eq_byte_iff (b c : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 c) = (b == c) := by
  by_cases h : b = c; · subst h; simp
  · simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; intro he; exact h (by bv_omega)

private theorem zext64_sub48_eq {b : BitVec 8} (hle : ¬(9 < (b - 0x30#8).toNat)) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) =
      BitVec.ofNat 64 (b - 0x30#8).toNat := by
  have hz : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) =
      BitVec.zeroExtend 64 (b - 0x30#8) := by revert b hle; decide
  rw [hz]; bv_omega

private theorem parseDecimalU8Digits_gt9 (acc : Nat) {b : BitVec 8} (rest : List (BitVec 8))
    (h : 9 < (b - 0x30#8).toNat) : parseDecimalU8Digits acc (b :: rest) = none := by
  unfold parseDecimalU8Digits; simp only [h, ↓reduceIte]

private theorem parseDecimalU8Digits_step_ok {acc d : Nat} {b : BitVec 8} (rest : List (BitVec 8))
    (hle : ¬(9 < (b - 0x30#8).toNat)) (hd : (b - 0x30#8).toNat = d) (hlt : acc * 10 + d < 256) :
    parseDecimalU8Digits acc (b :: rest) = parseDecimalU8Digits (acc * 10 + d) rest := by
  conv_lhs => unfold parseDecimalU8Digits
  simp only [hd, show ¬(9 < d) by omega, show ¬(256 ≤ acc * 10 + d) by omega, ↓reduceIte]

private theorem zext32_bne43_of_ne {b : BitVec 8} (h : b ≠ 0x2b#8) :
    (BitVec.zeroExtend 32 b != BitVec.truncate 32 43#64) = true := by revert b h; decide

private theorem parseDecimalU8Digits_step_ovf {acc d : Nat} {b : BitVec 8} (rest : List (BitVec 8))
    (hle : ¬(9 < (b - 0x30#8).toNat)) (hd : (b - 0x30#8).toNat = d) (hge : 256 ≤ acc * 10 + d) :
    parseDecimalU8Digits acc (b :: rest) = none := by
  conv_lhs => unfold parseDecimalU8Digits
  simp only [hd, show ¬(9 < d) by omega, hge, ↓reduceIte]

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
  · rename_i h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; by_cases hb : b0 = 0x2b#8 <;> (simp only [hb, ↓reduceIte]; rfl)

private abbrev AddrStackProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 96#64) (1200 + m.mallocStackNeed - 96) ∗
  ptsToUninit (rb.sp - 96#64) 12 ∗ ptsToUninit ((rb.sp - 96#64) + 12#64) 17 ∗
  ptsToUninit ((rb.sp - 96#64) + 29#64) 3 ∗
  ptsTo ((rb.sp - 96#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 96#64) + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 96#64) + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 96#64) + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private abbrev AddrPostProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp (1200 + m.mallocStackNeed) ∗
    (CliOptAddressOwn m.Block rb.x0 .full (parseCliAddress uuidTryParse bs) ∗
      ptsTo rb.x1 dqStr bs ∗
      m.Heap (physAvail - optAllocPhysCost (cliAddressAllocLen bs))
        (slotsAvail - optAllocSlotsCost (cliAddressAllocLen bs)))

set_option maxHeartbeats 400000 in
private theorem cli_address_digits_c4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail idx : Nat)
    (sid : Bool × List.Vector (BitVec 8) 16) (b0 : BitVec 8) (rest : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded addressAtom pl)
    (hlen63 : bs.length < 2 ^ 63) (hstr_bnd : rb.x1.toNat + bs.length ≤ 2 ^ 64)
    (hfind : findLastByte bs 0x2e#8 = some idx)
    (hsid : serviceIdParse uuidTryParse (bs.take idx) = some sid)
    (hsuf_drop : bs.drop (idx + 1) = b0 :: rest)
    (hsuf_len : (b0 :: rest).length = bs.length - (idx + 1))
    (hsplit_bs : ptsTo rb.x1 dqStr bs =
      (ptsTo rb.x1 dqStr (bs.take idx) ∗ ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
        ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))))
    (h_exit_none : ∀ (rbE : MachineRegs),
      parseCliAddress uuidTryParse bs = none →
      rbE.sp = rb.sp - 96#64 → rbE.x19 = rb.x0 → rbE.x29 = (rb.sp - 96#64) + 32#64 →
      Saved25 rb rbE →
      Reaches onExit (pl.atomAddr addressAtom.id + 0x160#64)
        (ctx ∗ regsOwn rbE ∗ AddrStackProp m rb ∗
          ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqStr bs ∗ m.Heap physAvail slotsAvail)
        (AddrPostProp m rb dqStr bs physAvail slotsAvail))
    (h_val_100 : ∀ (rbV : MachineRegs) (v : Nat), v < 256 →
      (parseDeviceIdBytes (bs.drop (idx + 1)) = if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none) →
      rbV.sp = rb.sp - 96#64 → rbV.x19 = rb.x0 → rbV.x20 = BitVec.ofNat 64 idx →
      rbV.x21 = rb.x1 → rbV.x24 = BitVec.ofNat 64 v →
      rbV.x29 = (rb.sp - 96#64) + 32#64 → Saved25 rb rbV →
      Reaches onExit (pl.atomAddr addressAtom.id + 0x100#64)
        (ctx ∗ regsOwn rbV ∗ AddrStackProp m rb ∗
          ptsTo rb.x1 dqStr (bs.take idx) ∗ ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1)) ∗
          ptsToUninit rb.x0 32 ∗ m.Heap physAvail slotsAvail)
        (AddrPostProp m rb dqStr bs physAvail slotsAvail)) :
    ∀ (rbD : MachineRegs) (digits : List (BitVec 8)) (digPtr : BitVec 64),
      digits ≠ [] → digits.length ≤ (b0 :: rest).length → digPtr.toNat + digits.length ≤ 2 ^ 64 →
      (parseDeviceIdBytes (b0 :: rest) =
        match parseDecimalU8Digits 0 digits with
        | none => none
        | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none) →
      rbD.sp = rb.sp - 96#64 → rbD.x8 = digPtr →
      rbD.x9 = BitVec.ofNat 64 digits.length → rbD.x19 = rb.x0 →
      rbD.x20 = BitVec.ofNat 64 idx → rbD.x21 = rb.x1 →
      rbD.x29 = (rb.sp - 96#64) + 32#64 → Saved25 rb rbD →
      ∀ (lead : List (BitVec 8)), lead ++ digits = b0 :: rest →
      digPtr = (rb.x1 + BitVec.ofNat 64 (idx + 1)) + BitVec.ofNat 64 lead.length →
      Reaches onExit (pl.atomAddr addressAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rbD ∗ AddrStackProp m rb ∗
          ptsTo rb.x1 dqStr (bs.take idx) ∗ ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr lead ∗ ptsTo digPtr dqStr digits ∗
          ptsToUninit rb.x0 32 ∗ m.Heap physAvail slotsAvail)
        (AddrPostProp m rb dqStr bs physAvail slotsAvail) := by
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hlt_idx : idx < bs.length := (findLastByte_some_props hfind).1
  intro rbD digits digPtr hdig_ne hdig_le hdig_bnd hdev_d hspD hx8D hx9D hx19D hx20D hx21D hx29D hsavD lead hlead hdigPtr
  have hdig_lt63 : digits.length < 2 ^ 63 := by simp at hdig_le hsuf_len; omega
  have hrD : rbD = { rbD with
      sp := rb.sp - 96#64, x8 := digPtr, x9 := BitVec.ofNat 64 digits.length,
      x19 := rb.x0, x20 := BitVec.ofNat 64 idx, x21 := rb.x1, x29 := (rb.sp - 96#64) + 32#64 } := by
    cases rbD; subst hspD hx8D hx9D hx19D hx20D hx21D hx29D; rfl
  rw [show regsOwn rbD = regsOwn _ from congrArg regsOwn hrD]
  have hrejoin_suf :
      (ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr lead ∗ ptsTo digPtr dqStr digits) =
        ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1)) := by
    have hlead_len := congrArg List.length hlead
    rw [hdigPtr, ← ptsTo_append (by simp at hlead_len hsuf_len ⊢; bv_omega), hlead, hsuf_drop]
  sym_steps; sym_branch hbhs3
  · sym_step
    have h_loop : ∀ (rem pfx : List (BitVec 8)) (acc : Nat) (hacc : acc < 256) (rbL : MachineRegs),
        pfx ++ rem = digits → parseDecimalU8Digits 0 digits = parseDecimalU8Digits acc rem →
        rbL.sp = rb.sp - 96#64 → rbL.x8 = digPtr + BitVec.ofNat 64 pfx.length →
        rbL.x9 = BitVec.ofNat 64 rem.length → rbL.x19 = rb.x0 →
        rbL.x20 = BitVec.ofNat 64 idx → rbL.x21 = rb.x1 →
        rbL.x24 = BitVec.ofNat 64 acc → rbL.x29 = (rb.sp - 96#64) + 32#64 → Saved25 rb rbL →
        Reaches onExit (pl.atomAddr addressAtom.id + 0x124#64)
          (ctx ∗ regsOwn rbL ∗ AddrStackProp m rb ∗
            ptsTo rb.x1 dqStr (bs.take idx) ∗ ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
            ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr lead ∗ ptsTo digPtr dqStr pfx ∗
            ptsTo (digPtr + BitVec.ofNat 64 pfx.length) dqStr rem ∗
            ptsToUninit rb.x0 32 ∗ m.Heap physAvail slotsAvail)
          (AddrPostProp m rb dqStr bs physAvail slotsAvail) := by
      intro rem
      induction rem with
      | nil =>
        intro pfx acc hacc rbL hpfx hinv hspL hx8L hx9L hx19L hx20L hx21L hx24L hx29L hsavL
        have hrL : rbL = { rbL with
            sp := rb.sp - 96#64, x9 := 0#64, x19 := rb.x0, x20 := BitVec.ofNat 64 idx,
            x21 := rb.x1, x24 := BitVec.ofNat 64 acc, x29 := (rb.sp - 96#64) + 32#64 } := by
          cases rbL; simp only [List.length_nil] at hx9L
          subst hspL hx9L hx19L hx20L hx21L hx24L hx29L; rfl
        rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrL]
        rw [List.append_nil] at hpfx; subst hpfx
        sym_step
        refine reaches_inspect_regs fun rbV hrbV => ?_
        simp only [ptsTo_nil]; sep_rw [Entails.of_eq hrejoin_suf]
        exact Reaches.mono_pre (by sep_frame)
          (h_val_100 rbV acc hacc (by rw [hsuf_drop, hdev_d, hinv]; rfl)
            (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV])
            (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV]; exact hsavL.step))
      | cons bc rem' ih =>
        intro pfx acc hacc rbL hpfx hinv hspL hx8L hx9L hx19L hx20L hx21L hx24L hx29L hsavL
        have hrL : rbL = { rbL with
            sp := rb.sp - 96#64, x8 := digPtr + BitVec.ofNat 64 pfx.length,
            x9 := BitVec.ofNat 64 (bc :: rem').length, x19 := rb.x0,
            x20 := BitVec.ofNat 64 idx, x21 := rb.x1, x24 := BitVec.ofNat 64 acc,
            x29 := (rb.sp - 96#64) + 32#64 } := by
          cases rbL; subst hspL hx8L hx9L hx19L hx20L hx21L hx24L hx29L; rfl
        let ba : BitVec 8 := BitVec.ofNat 8 acc
        have hba_nat : ba.toNat = acc := by dsimp [ba]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc]
        have hba64 : BitVec.ofNat 64 acc = BitVec.zeroExtend 64 ba := by dsimp [ba]; bv_omega
        rw [hba64] at hrL
        rw [show regsOwn rbL = regsOwn _ from congrArg regsOwn hrL]
        have hrem_ne0 : BitVec.ofNat 64 (bc :: rem').length ≠ 0#64 :=
          ofNat64_ne_zero (by simp) (by have := congrArg List.length hpfx; simp at this ⊢; omega)
        have hjoin_pr :
            (ptsTo digPtr dqStr pfx ∗ ptsTo (digPtr + BitVec.ofNat 64 pfx.length) dqStr (bc :: rem')) =
              ptsTo digPtr dqStr digits := by
          rw [← ptsTo_append (by have := congrArg List.length hpfx; simp at this ⊢; omega), hpfx]
        sym_branch hcbz_r
        · exact (hrem_ne0 (by simpa using hcbz_r)).elim
        · by_cases h26 : 26 ≤ acc
          · sym_steps; sym_branch htst
            · have hp_none : parseCliAddress uuidTryParse bs = none := by
                have hd_none : parseDecimalU8Digits acc (bc :: rem') = none := by
                  unfold parseDecimalU8Digits; dsimp only; split
                  · rfl
                  · simp only [show 256 ≤ acc * 10 + (bc - 0x30#8).toNat by omega, ↓reduceIte]
                simp [parseCliAddress, hfind, hsid, hsuf_drop, hdev_d, hinv, hd_none]
              refine reaches_inspect_regs fun rbE hrbE => ?_
              sep_rw [Entails.of_eq hjoin_pr]; sep_rw [Entails.of_eq hrejoin_suf]; sep_rw [Entails.of_eq hsplit_bs.symm]
              exact Reaches.mono_pre (by sep_frame)
                (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavL.step))
            · exfalso; have h26b : 26 ≤ ba.toNat := by rw [hba_nat]; exact h26
              generalize hba_eq : ba = b at htst h26b
              clear hba_eq hacc hpfx hinv hx24L hrL hba_nat hba64 ba; revert b h26b htst; decide
          · sym_steps; sym_branch htst
            · exfalso; have hlt26b : ba.toNat < 26 := by rw [hba_nat]; omega
              generalize hba_eq : ba = b at htst hlt26b
              clear hba_eq hacc hpfx hinv hx24L hrL hba_nat hba64 ba; revert b hlt26b htst; decide
            · obtain ⟨ia, hia⟩ : ∃ ia : Fin 26, acc = ia.val := ⟨⟨acc, by omega⟩, rfl⟩
              have hba_ia : BitVec.zeroExtend 64 ba = BitVec.ofNat 64 ia.val := by rw [← hba64, hia]
              rw [hba_ia]
              have hcons_bc : ptsTo (digPtr + BitVec.ofNat 64 pfx.length) dqStr (bc :: rem') =
                  (ptsTo (digPtr + BitVec.ofNat 64 pfx.length) dqStr [bc] ∗
                    ptsTo (digPtr + BitVec.ofNat 64 (pfx ++ [bc]).length) dqStr rem') := by
                change ptsTo _ _ ([bc] ++ rem') = _; have := congrArg List.length hpfx; simp at this
                have hpl1 : BitVec.ofNat 64 pfx.length + 1#64 = BitVec.ofNat 64 (pfx.length + 1) := by bv_omega
                rw [ptsTo_append (by simp; omega), List.length_singleton, BitVec.add_assoc, hpl1, List.length_append, List.length_singleton]
              sep_rw [Entails.of_eq hcons_bc]; sym_steps; sym_branch hd_hi
              · have hd_gt9 : 9 < (bc - 0x30#8).toNat := by generalize hc : bc = c at hd_hi ⊢; clear hc; revert c hd_hi; decide
                have hp_none : parseCliAddress uuidTryParse bs = none := by
                  simp [parseCliAddress, hfind, hsid, hsuf_drop, hdev_d, hinv, parseDecimalU8Digits_gt9 _ _ hd_gt9]
                refine reaches_inspect_regs fun rbE hrbE => ?_
                sep_rw [Entails.of_eq hcons_bc.symm]; sep_rw [Entails.of_eq hjoin_pr]
                sep_rw [Entails.of_eq hrejoin_suf]; sep_rw [Entails.of_eq hsplit_bs.symm]
                exact Reaches.mono_pre (by sep_frame)
                  (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavL.step))
              · have hd_le9 : ¬(9 < (bc - 0x30#8).toNat) := by generalize hc : bc = c at hd_hi ⊢; clear hc; revert c hd_hi; decide
                obtain ⟨jd, hjd⟩ : ∃ jd : Fin 10, (bc - 0x30#8).toNat = jd.val := ⟨⟨(bc - 0x30#8).toNat, by omega⟩, rfl⟩
                rw [zext64_sub48_eq hd_le9, hjd]
                have hrem_sub1 : BitVec.ofNat 64 (bc :: rem').length - 1#64 = BitVec.ofNat 64 rem'.length := by
                  have := congrArg List.length hpfx; simp at this ⊢; bv_omega
                sym_steps; sym_branch htbz0
                · have hlt256 : ia.val * 10 + jd.val < 256 := by clear hia hba_ia hjd; revert ia jd htbz0; decide
                  have hpfx_join : (ptsTo digPtr dqStr pfx ∗ ptsTo (digPtr + BitVec.ofNat 64 pfx.length) dqStr [bc]) =
                      ptsTo digPtr dqStr (pfx ++ [bc]) := by
                    have := congrArg List.length hpfx; simp at this; rw [ptsTo_append (by simp; omega)]
                  refine reaches_inspect_regs fun rbN hrbN => ?_
                  sep_rw [Entails.of_eq hpfx_join]
                  exact Reaches.mono_pre (by sep_frame)
                    (ih (pfx ++ [bc]) (ia.val * 10 + jd.val) hlt256 rbN (by rw [List.append_assoc]; exact hpfx)
                      (by rw [hinv, hia, parseDecimalU8Digits_step_ok _ hd_le9 hjd hlt256])
                      (by rw [hrbN]) (by rw [hrbN]; simp) (by rw [hrbN]; exact hrem_sub1)
                      (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN])
                      (by rw [hrbN]; dsimp; clear hrbN hia hba_ia hjd htbz0 hlt256; revert ia jd; decide)
                      (by rw [hrbN]) (by rw [hrbN]; exact hsavL.step))
                · have hge256 : 256 ≤ ia.val * 10 + jd.val := by clear hia hba_ia hjd; revert ia jd htbz0; decide
                  have hp_none : parseCliAddress uuidTryParse bs = none := by
                    have hd_none : parseDecimalU8Digits 0 digits = none := by
                      rw [hinv, hia, parseDecimalU8Digits_step_ovf _ hd_le9 hjd hge256]
                    simp [parseCliAddress, hfind, hsid, hsuf_drop, hdev_d, hd_none]
                  refine reaches_inspect_regs fun rbE hrbE => ?_
                  sep_rw [Entails.of_eq hcons_bc.symm]; sep_rw [Entails.of_eq hjoin_pr]
                  sep_rw [Entails.of_eq hrejoin_suf]; sep_rw [Entails.of_eq hsplit_bs.symm]
                  exact Reaches.mono_pre (by sep_frame)
                    (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavL.step))
    refine reaches_inspect_regs fun rbL0 hrbL0 => Reaches.mono_pre (by simp only [ptsTo_nil]; sep_frame)
      (h_loop digits [] 0 (by decide) rbL0 rfl rfl (by rw [hrbL0]) (by rw [hrbL0]; simp)
        (by rw [hrbL0]) (by rw [hrbL0]) (by rw [hrbL0]) (by rw [hrbL0]) (by rw [hrbL0]; rfl)
        (by rw [hrbL0]) (by rw [hrbL0]; exact hsavD.step))
  · have hdig_lt3 : digits.length < 3 := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : digits.length < 18446744073709551616), decide_eq_false_iff_not] at hbhs3; omega
    cases digits with
    | nil => exact (hdig_ne rfl).elim
    | cons d0 drest =>
      sym_branch hcbz_d
      · exact (@ofNat64_ne_zero (d0 :: drest).length (by simp) (by simp at hdig_lt3 ⊢; omega) (by simpa using hcbz_d)).elim
      · have hd0_split : ptsTo digPtr dqStr (d0 :: drest) =
            (ptsTo digPtr dqStr [d0] ∗ ptsTo (digPtr + 1#64) dqStr drest) := by
          change ptsTo _ _ ([d0] ++ drest) = _; rw [ptsTo_append (by simp at hdig_bnd ⊢; omega), List.length_singleton]
        sep_rw [Entails.of_eq hd0_split]; sym_steps; sym_branch hd0_hi
        · have hd0_gt9 : 9 < (d0 - 0x30#8).toNat := by generalize hc : d0 = c at hd0_hi ⊢; clear hc; revert c hd0_hi; decide
          have hp_none : parseCliAddress uuidTryParse bs = none := by
            simp [parseCliAddress, hfind, hsid, hsuf_drop, hdev_d, parseDecimalU8Digits_gt9 _ _ hd0_gt9]
          refine reaches_inspect_regs fun rbE hrbE => ?_
          sep_rw [Entails.of_eq hd0_split.symm]; sep_rw [Entails.of_eq hrejoin_suf]; sep_rw [Entails.of_eq hsplit_bs.symm]
          exact Reaches.mono_pre (by sep_frame)
            (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavD.step))
        · have hd0_le9 : ¬(9 < (d0 - 0x30#8).toNat) := by generalize hc : d0 = c at hd0_hi ⊢; clear hc; revert c hd0_hi; decide
          obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 10, (d0 - 0x30#8).toNat = i0.val := ⟨⟨(d0 - 0x30#8).toNat, by omega⟩, rfl⟩
          rw [zext64_sub48_eq hd0_le9, hi0]; sym_steps; sym_branch hbeq1
          · cases drest with
            | cons d1 drest2 =>
              cases drest2 with | cons _ _ => simp at hdig_lt3; omega | nil => exfalso; simp at hbeq1
            | nil =>
              refine reaches_inspect_regs fun rbV hrbV => ?_
              sep_rw [Entails.of_eq hd0_split.symm]; sep_rw [Entails.of_eq hrejoin_suf]
              exact Reaches.mono_pre (by sep_frame)
                (h_val_100 rbV i0.val (by omega)
                  (by rw [hsuf_drop, hdev_d, parseDecimalU8Digits_step_ok _ hd0_le9 hi0 (by omega), Nat.zero_mul, Nat.zero_add]; rfl)
                  (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV])
                  (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV]; exact hsavD.step))
          · cases drest with
            | nil => exfalso; simp at hbeq1
            | cons d1 drest2 =>
              cases drest2 with
              | cons _ _ => simp at hdig_lt3; omega
              | nil =>
                sym_steps; sym_branch hd1_hi
                · have hd1_gt9 : 9 < (d1 - 0x30#8).toNat := by generalize hc : d1 = c at hd1_hi ⊢; clear hc; revert c hd1_hi; decide
                  have hp_none : parseCliAddress uuidTryParse bs = none := by
                    have hd_none : parseDecimalU8Digits 0 [d0, d1] = none := by
                      rw [parseDecimalU8Digits_step_ok _ hd0_le9 hi0 (by omega), parseDecimalU8Digits_gt9 _ _ hd1_gt9]
                    simp [parseCliAddress, hfind, hsid, hsuf_drop, hdev_d, hd_none]
                  refine reaches_inspect_regs fun rbE hrbE => ?_
                  sep_rw [Entails.of_eq hd0_split.symm]; sep_rw [Entails.of_eq hrejoin_suf]; sep_rw [Entails.of_eq hsplit_bs.symm]
                  exact Reaches.mono_pre (by sep_frame)
                    (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavD.step))
                · have hd1_le9 : ¬(9 < (d1 - 0x30#8).toNat) := by generalize hc : d1 = c at hd1_hi ⊢; clear hc; revert c hd1_hi; decide
                  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 10, (d1 - 0x30#8).toNat = i1.val := ⟨⟨(d1 - 0x30#8).toNat, by omega⟩, rfl⟩
                  rw [zext64_sub48_eq hd1_le9, hi1]; sym_step; sym_step
                  refine reaches_inspect_regs fun rbV hrbV => ?_
                  sep_rw [Entails.of_eq hd0_split.symm]; sep_rw [Entails.of_eq hrejoin_suf]
                  exact Reaches.mono_pre (by sep_frame)
                    (h_val_100 rbV (i0.val * 10 + i1.val) (by omega)
                      (by rw [hsuf_drop, hdev_d, parseDecimalU8Digits_step_ok _ hd0_le9 hi0 (by omega),
                          Nat.zero_mul, Nat.zero_add, parseDecimalU8Digits_step_ok _ hd1_le9 hi1 (by omega)]; rfl)
                      (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV]) (by rw [hrbV])
                      (by rw [hrbV]; dsimp; clear hrbV hi0 hi1; revert i0 i1; decide)
                      (by rw [hrbV]) (by rw [hrbV]; exact hsavD.step))

set_option maxHeartbeats 400000 in
theorem cli_address_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dqStr bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded addressAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmr_ctx : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have v40 := hpl.no_veneers addressAtom.id 0x40; have v70 := hpl.no_veneers addressAtom.id 0x70
  have v184 := hpl.no_veneers addressAtom.id 0x184; have v194 := hpl.no_veneers addressAtom.id 0x194
  have v1a8 := hpl.no_veneers addressAtom.id 0x1a8
  have hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dqStr bs) :=
    AbiCallOk.mono_ctx hmr_ctx (memrchr_sym_ok strPtr dqStr bs hpl.sym_memrchr)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hext.runtimeCtx hext.mallocCtx
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliAddressSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hlen63, hsret32, hstr_bnd, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  sym_stack_alloc 96
  have hs12_17 := sp96_sret17_bnd hsp_bound
  stack_frame split (rb.sp - 96#64) [12, 17, 3, 16, 16, 16, 16]
  have h_exit_none : ∀ (rbE : MachineRegs),
      parseCliAddress uuidTryParse bs = none →
      rbE.sp = rb.sp - 96#64 → rbE.x19 = rb.x0 → rbE.x29 = (rb.sp - 96#64) + 32#64 →
      Saved25 rb rbE →
      Reaches onExit (pl.atomAddr addressAtom.id + 0x160#64)
        (ctx ∗ regsOwn rbE ∗ AddrStackProp m rb ∗
          ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dqStr bs ∗ m.Heap physAvail slotsAvail)
        (AddrPostProp m rb dqStr bs physAvail slotsAvail) := by
    intro rbE hnone hspE hx19E hx29E hsavE
    have hrE : rbE = { rbE with sp := rb.sp - 96#64, x19 := rb.x0, x29 := (rb.sp - 96#64) + 32#64 } := by
      cases rbE; subst hspE hx19E hx29E; rfl
    have hpost_none : AddrPostProp m rb dqStr bs physAvail slotsAvail =
        fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (1200 + m.mallocStackNeed) ∗
          (CliOptAddressOwn m.Block rb.x0 .full none ∗ ptsTo rb.x1 dqStr bs ∗ m.Heap physAvail slotsAvail) := by
      funext pc'; dsimp only [AddrPostProp, cliAddressAllocLen]; rw [hnone]; rfl
    rw [show regsOwn rbE = regsOwn _ from congrArg regsOwn hrE, hpost_none]; dsimp only [AddrStackProp]
    rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 24) (by decide)]
    refine reaches_mat_uninit (rb.x0 + 8#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_
    sym_steps; stack_frame join (rb.sp - 96#64); sym_stack_free
    rcases hsavE with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
    sym_ret; refine Entails.trans ?_ (bupd_intro _); dsimp only [CliOptAddressOwn]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ tail24)
    exact pure_sepConj_intro_left ⟨by omega, htail24⟩ (by sep_cancel)
  sym_steps; rw [hx2]
  have hpure_mr : rb.x1 = rb.x1 ∧ BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length ∧
      rb.x1.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 := ⟨rfl, rfl, hstr_bnd, by omega⟩
  sym_call hmemrchr
  have hsav_mr := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hmr_post⟩
  have h46_8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 0x2e#8 := rfl
  rw [h46_8] at hmr_post
  cases hfind : findLastByte bs 0x2e#8 with
  | none =>
    rw [hfind] at hmr_post
    have hparse_none : parseCliAddress uuidTryParse bs = none := by simp [parseCliAddress, hfind]
    sym_steps; rw [hmr_post]; sym_step
    exact reaches_inspect_regs fun rbE hrbE => Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
      (h_exit_none rbE hparse_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsav_mr.step))
  | some idx =>
    rw [hfind] at hmr_post; rcases hmr_post with ⟨hmr_x0, hmr_x1⟩
    obtain ⟨hlt_idx, hbs_idx, _⟩ := findLastByte_some_props hfind
    have hsplit_bs : ptsTo rb.x1 dqStr bs =
        (ptsTo rb.x1 dqStr (bs.take idx) ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
          ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1))) := by
      conv_lhs => rw [slice_split_at_byte hlt_idx, hbs_idx]
      have htl : (bs.take idx).length = idx := List.length_take_of_le (by omega)
      have hdl : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
      rw [List.append_assoc, ptsTo_append (by simp [htl, hdl]; omega), htl,
          ptsTo_append (by simp [hdl]; omega), List.length_singleton, BitVec.add_assoc]
      have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by bv_omega
      rw [hidx1]
    sym_steps; rw [hmr_x0, hmr_x1]; sym_step
    have _ : True := trivial
    · sym_steps; sym_branch hbhs
      · exfalso
        simp only [BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : idx < 18446744073709551616),
          decide_eq_true_eq] at hbhs; omega
      · sep_rw [Entails.of_eq hsplit_bs]
        sym_steps
        have _ : True := trivial
        · have htl_idx : (bs.take idx).length = idx := List.length_take_of_le (by omega)
          have hsid_call := hext.service_id_parse_ok ((rb.sp - 96#64) + 12#64) rb.x1 dqStr (bs.take idx)
          have htl_bv : BitVec.ofNat 64 idx = BitVec.ofNat 64 (bs.take idx).length :=
            congrArg (BitVec.ofNat 64) htl_idx.symm
          have htl63 : (bs.take idx).length < 2 ^ 63 := by omega
          have htl_bnd : rb.x1.toNat + (bs.take idx).length ≤ 2 ^ 64 := by omega
          sym_call hsid_call
          have hsav_sid := saved25_of_cs hsav_mr ‹CalleeSavedPreserved _ _›
          cases hsid : serviceIdParse uuidTryParse (bs.take idx) with
          | none =>
            have hparse_none : parseCliAddress uuidTryParse bs = none := by simp [parseCliAddress, hfind, hsid]
            dsimp only [ServiceIdOptOwn]
            sym_open_inv as ⟨tail16, _, htail16⟩
            have hcons2 : ptsTo ((rb.sp - 96#64) + 12#64) .full (2#8 :: tail16) =
                (ptsTo ((rb.sp - 96#64) + 12#64) .full [2#8] ∗ ptsTo ((rb.sp - 96#64) + 13#64) .full tail16) := by
              change ptsTo _ _ ([2#8] ++ tail16) = _
              rw [ptsTo_append (by simp [htail16])]; simp only [List.length_singleton, BitVec.add_assoc]; rfl
            generalize hk2 : (2#8 : BitVec 8) = k2 at hcons2
            sep_rw [Entails.of_eq hcons2]
            sym_steps; rw [← hk2] at hcons2 ⊢; sym_step
            refine reaches_inspect_regs fun rbE hrbE => ?_
            sep_rw [Entails.of_eq hcons2.symm]
            refine reaches_forget_ptsTo ((rb.sp - 96#64) + 12#64) 17
              (by sep_cancel; exact Entails.rfl) (by simp [htail16]) ?_
            sep_rw [Entails.of_eq hsplit_bs.symm]
            exact Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
              (h_exit_none rbE hparse_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsav_sid.step))
          | some sid =>
            have hidx_36_40 : idx = 36 ∨ idx = 40 := by
              have h := serviceIdParse_some_len hsid; rwa [htl_idx] at h
            dsimp only [ServiceIdOptOwn, ServiceIdAt]
            sym_open_inv as ⟨_⟩
            have hcons_sid : ptsTo ((rb.sp - 96#64) + 12#64) .full (kindByte sid.1 :: sid.2.toList) =
                (ptsTo ((rb.sp - 96#64) + 12#64) .full [kindByte sid.1] ∗
                  ptsTo ((rb.sp - 96#64) + 13#64) .full sid.2.toList) := by
              change ptsTo _ _ ([kindByte sid.1] ++ sid.2.toList) = _
              rw [ptsTo_append (by simp)]; simp only [List.length_singleton, BitVec.add_assoc]; rfl
            sep_rw [Entails.of_eq hcons_sid]
            sym_steps; sym_branch hbeq2
            · exfalso; rw [kindByte_zext32_ne2 sid.1] at hbeq2; cases hbeq2
            · sep_rw [Entails.of_eq hcons_sid.symm]
              refine reaches_forget_ptsTo ((rb.sp - 96#64) + 12#64) 17
                (by sep_cancel; exact Entails.rfl) (by simp) ?_
              let suf := bs.drop (idx + 1)
              have hsuf_len : suf.length = bs.length - (idx + 1) := List.length_drop
              have hidx1_bv : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by bv_omega
              have hsuf_bv : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (idx + 1) = BitVec.ofNat 64 suf.length := by
                rw [hsuf_len]; bv_omega
              have h_val_100 : ∀ (rbV : MachineRegs) (v : Nat), v < 256 →
                  (parseDeviceIdBytes (bs.drop (idx + 1)) = if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none) →
                  rbV.sp = rb.sp - 96#64 → rbV.x19 = rb.x0 → rbV.x20 = BitVec.ofNat 64 idx →
                  rbV.x21 = rb.x1 → rbV.x24 = BitVec.ofNat 64 v →
                  rbV.x29 = (rb.sp - 96#64) + 32#64 → Saved25 rb rbV →
                  Reaches onExit (pl.atomAddr addressAtom.id + 0x100#64)
                    (ctx ∗ regsOwn rbV ∗ AddrStackProp m rb ∗
                      ptsTo rb.x1 dqStr (bs.take idx) ∗ ptsTo (rb.x1 + BitVec.ofNat 64 idx) dqStr [0x2e#8] ∗
                      ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (bs.drop (idx + 1)) ∗
                      ptsToUninit rb.x0 32 ∗ m.Heap physAvail slotsAvail)
                    (AddrPostProp m rb dqStr bs physAvail slotsAvail) := by
                intro rbV v hv hdev_eq hspV hx19V hx20V hx21V hx24V hx29V hsavV
                have hrV : rbV = { rbV with
                    sp := rb.sp - 96#64, x19 := rb.x0, x20 := BitVec.ofNat 64 idx,
                    x21 := rb.x1, x24 := BitVec.ofNat 64 v, x29 := (rb.sp - 96#64) + 32#64 } := by
                  cases rbV; subst hspV hx19V hx20V hx21V hx24V hx29V; rfl
                let bv : BitVec 8 := BitVec.ofNat 8 v
                have hbv_nat : bv.toNat = v := by dsimp [bv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
                have hbv64 : BitVec.ofNat 64 v = BitVec.zeroExtend 64 bv := by dsimp [bv]; bv_omega
                rw [hbv64] at hrV; rw [show regsOwn rbV = regsOwn _ from congrArg regsOwn hrV]; dsimp only [AddrStackProp]
                sym_steps; sym_branch hble
                · have hbad : ¬(1 ≤ v ∧ v ≤ 127) := by
                    rw [← hbv_nat]; generalize hbv_eq : bv = b at hble ⊢
                    clear hbv_eq hv hdev_eq hx24V hrV hbv_nat hbv64 bv; revert b hble; decide
                  have hp_none : parseCliAddress uuidTryParse bs = none := by
                    simp [parseCliAddress, hfind, hsid, hdev_eq, hbad]
                  refine reaches_inspect_regs fun rbE hrbE => ?_
                  sep_rw [Entails.of_eq hsplit_bs.symm]
                  exact Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
                    (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsavV.step))
                · have hgood : 1 ≤ v ∧ v ≤ 127 := by
                    rw [← hbv_nat]; generalize hbv_eq : bv = b at hble ⊢
                    clear hbv_eq hv hdev_eq hx24V hrV hbv_nat hbv64 bv; revert b hble; decide
                  have hp_some : parseCliAddress uuidTryParse bs = some (bs.take idx, BitVec.ofNat 8 v) := by
                    simp [parseCliAddress, hfind, hsid, hdev_eq, hgood]
                  have halloc_len : cliAddressAllocLen bs = idx := by
                    dsimp [cliAddressAllocLen]; rw [hp_some]; dsimp; exact htl_idx
                  have hidx_nz : idx ≠ 0 := by omega
                  have hidx_nat : (BitVec.ofNat 64 idx).toNat = idx := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hpost_some : AddrPostProp m rb dqStr bs physAvail slotsAvail =
                      fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                        regsOwn rb' ∗ StackBelow rb.sp (1200 + m.mallocStackNeed) ∗
                        (CliOptAddressOwn m.Block rb.x0 .full (some (bs.take idx, BitVec.ofNat 8 v)) ∗
                          ptsTo rb.x1 dqStr bs ∗
                          m.Heap (physAvail - mallocPhysCost idx) (slotsAvail - mallocSlotsCost idx)) := by
                    funext pc'; dsimp only [AddrPostProp]; rw [halloc_len, hp_some]
                    simp only [optAllocPhysCost, optAllocSlotsCost, hidx_nz, ↓reduceIte]
                  rw [halloc_len] at hphys hslots
                  simp only [optAllocPhysCost, optAllocSlotsCost, hidx_nz, ↓reduceIte] at hphys hslots
                  rw [hpost_some]
                  sym_branch htbz63
                  · sym_branch hcbz_idx
                    · exfalso; rcases hidx_36_40 with rfl | rfl <;> simp at hcbz_idx
                    · sym_call hshim
                      have hsav_sh := saved25_of_cs hsavV ‹CalleeSavedPreserved _ _›
                      sym_steps
                      have hpure_a :
                          1 ≤ (BitVec.ofNat 64 idx).toNat ∧ (BitVec.ofNat 64 idx).toNat ≤ MAX_MALLOC_REQ ∧
                          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 idx).toNat ∧
                          mallocPhysCost (BitVec.ofNat 64 idx).toNat ≤ physAvail ∧
                          mallocSlotsCost (BitVec.ofNat 64 idx).toNat ≤ slotsAvail := by
                        rw [hidx_nat]; exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
                      sym_call halloc
                      have hsav_a := saved25_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
                      sym_open_inv as ⟨hp_ne, _, _, hp_bnd⟩
                      obtain ⟨bufPtr, hbp_eq⟩ := exists_eq_of_ne hp_ne
                      rw [hbp_eq] at hp_ne hp_bnd ⊢; rw [hidx_nat] at hp_bnd ⊢
                      sym_branch hoom
                      · exfalso; simp [hp_ne] at hoom
                      · sym_steps
                        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqStr (bs.take idx)) :=
                          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqStr (bs.take idx) hpl.sym_memcpy)
                        have hmc_pure :
                            (bs.take idx).length = (BitVec.ofNat 64 idx).toNat ∧
                            bufPtr.toNat + (BitVec.ofNat 64 idx).toNat ≤ 2 ^ 64 ∧
                            rb.x1.toNat + (BitVec.ofNat 64 idx).toNat ≤ 2 ^ 64 := by
                          rw [hidx_nat]; exact ⟨htl_idx, hp_bnd, by omega⟩
                        rw [show ptsToUninit bufPtr idx = ptsToUninit bufPtr (BitVec.ofNat 64 idx).toNat by rw [hidx_nat]]
                        sym_call hmc
                        have hsav_mc := saved25_of_cs hsav_a ‹CalleeSavedPreserved _ _›
                        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 16) (by decide),
                            ptsToUninit_add (addr := rb.x0 + 16#64) (m := 8) (n := 8) (by decide),
                            ptsToUninit_add (addr := (rb.x0 + 16#64) + 8#64) (m := 1) (n := 7) (by decide)]
                        simp only [BitVec.add_assoc]
                        refine reaches_mat_uninit (rb.x0 + 25#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
                        sym_steps; stack_frame join (rb.sp - 96#64); sym_stack_free
                        rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 idx) bufPtr]
                        have htrunc_v : BitVec.truncate 8 (BitVec.zeroExtend 64 bv) = BitVec.ofNat 8 v := by
                          dsimp [bv]; bv_omega
                        rw [htrunc_v]; sep_rw [Entails.of_eq hsplit_bs.symm]
                        rcases hsav_mc with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
                        sym_ret; refine Entails.trans ?_ (bupd_intro _); sep_cancel
                        dsimp only [CliOptAddressOwn, CliAddressOwn, RustVecU8Own]
                        refine Entails.trans ?_ (sepExists_intro _ pad7)
                        refine pure_sepConj_intro_left ⟨by omega, hpad7⟩ ?_
                        sep_cancel
                        refine Entails.trans ?_ (sepExists_intro _ idx)
                        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
                        simp only [hidx_nz, ↓reduceIte, htl_idx, Nat.sub_self, ptsToUninit_zero]
                        exact pure_sepConj_intro_left ⟨by omega, Nat.le_refl _, by omega, hp_ne, hp_bnd⟩ (by sep_cancel)
                  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz63; simp at htbz63
              -- Parse `suf` starting at `+0x080`:
              sym_steps; rw [hidx1_bv, hsuf_bv]
              cases hsuf_eq : suf with
              | nil =>
                simp only [List.length_nil]
                have hp_none : parseCliAddress uuidTryParse bs = none := by
                  simp [parseCliAddress, hfind, hsid, show bs.drop (idx + 1) = [] from hsuf_eq, parseDeviceIdBytes]
                sym_step
                refine reaches_inspect_regs fun rbE hrbE => ?_
                sep_rw [Entails.of_eq hsplit_bs.symm]
                exact Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
                  (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsav_sid.step))
              | cons b0 rest =>
                have hsuf_drop : bs.drop (idx + 1) = b0 :: rest := hsuf_eq
                have hsuf_len : (b0 :: rest).length = bs.length - (idx + 1) := by rw [← hsuf_drop]; exact List.length_drop
                have hsuf_ne0 : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 :=
                  ofNat64_ne_zero (by simp) (by simp at hsuf_len ⊢; omega)
                sep_rw [Entails.of_eq (congrArg (ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr) hsuf_drop)]
                sym_branch hcbz_s
                · exact (hsuf_ne0 (by simpa using hcbz_s)).elim
                · have h_digits_c4 := cli_address_digits_c4_ok m rb dqStr bs physAvail slotsAvail idx sid b0 rest
                    hcode hlen63 hstr_bnd hfind hsid hsuf_drop hsuf_len hsplit_bs h_exit_none h_val_100
                  have hb0_split : ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr (b0 :: rest) =
                      (ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr [b0] ∗
                        ptsTo ((rb.x1 + BitVec.ofNat 64 (idx + 1)) + 1#64) dqStr rest) := by
                    change ptsTo _ _ ([b0] ++ rest) = _
                    rw [ptsTo_append (by clear hphys hslots; simp at hsuf_len ⊢; bv_omega), List.length_singleton]
                  cases rest with
                  | nil =>
                    sym_steps; sym_branch h43
                    · have hb43 : b0 = 0x2b#8 := by
                        have h := zext32_eq_byte_iff b0 0x2b#8
                        rw [show BitVec.truncate 32 43#64 = BitVec.zeroExtend 32 0x2b#8 from rfl] at h43
                        simp [beq_iff_eq] at h h43; exact h.mp h43
                      subst hb43
                      have hp_none : parseCliAddress uuidTryParse bs = none := by
                        simp [parseCliAddress, hfind, hsid, hsuf_drop, parseDeviceIdBytes]
                      refine reaches_inspect_regs fun rbE hrbE => ?_
                      sep_rw [Entails.of_eq (congrArg (ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr) hsuf_drop.symm)]
                      sep_rw [Entails.of_eq hsplit_bs.symm]
                      exact Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
                        (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsav_sid.step))
                    · have hne43 : b0 ≠ 0x2b#8 := by intro he; subst he; simp at h43
                      sym_steps; sym_branch h45
                      · have hb45 : b0 = 0x2d#8 := by
                          have h := zext32_eq_byte_iff b0 0x2d#8
                          rw [show BitVec.truncate 32 45#64 = BitVec.zeroExtend 32 0x2d#8 from rfl] at h45
                          simp [beq_iff_eq] at h h45; exact h.mp h45
                        subst hb45
                        have hp_none : parseCliAddress uuidTryParse bs = none := by
                          simp [parseCliAddress, hfind, hsid, hsuf_drop, parseDeviceIdBytes]
                        refine reaches_inspect_regs fun rbE hrbE => ?_
                        sep_rw [Entails.of_eq (congrArg (ptsTo (rb.x1 + BitVec.ofNat 64 (idx + 1)) dqStr) hsuf_drop.symm)]
                        sep_rw [Entails.of_eq hsplit_bs.symm]
                        exact Reaches.mono_pre (by dsimp only [AddrStackProp]; sep_frame)
                          (h_exit_none rbE hp_none (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]; exact hsav_sid.step))
                      · have hne45 : b0 ≠ 0x2d#8 := by intro he; subst he; simp at h45
                        sym_step; sym_step; sym_step; sym_step; sym_step
                        refine reaches_inspect_regs fun rbD hrbD => Reaches.mono_pre
                          (by dsimp only [AddrStackProp]; simp only [ptsTo_nil]; sep_frame)
                          (h_digits_c4 rbD [b0] (rb.x1 + BitVec.ofNat 64 (idx + 1)) (by simp) (Nat.le_refl _)
                            (by clear hphys hslots; simp at hsuf_len ⊢; bv_omega) (parseDeviceIdBytes_one hne43 hne45)
                            (by rw [hrbD]) (by rw [hrbD, zext32_bne43_of_ne hne43]; simp)
                            (by rw [hrbD, zext32_bne43_of_ne hne43]; simp) (by rw [hrbD]) (by rw [hrbD])
                            (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD]; exact hsav_sid.step) [] rfl (by simp))
                  | cons b1 rest' =>
                    have hlen_ge2 : BitVec.ofNat 64 (b0 :: b1 :: rest').length ≠ 1#64 := by
                      intro he; have ht := congrArg BitVec.toNat he
                      simp only [List.length_cons, BitVec.toNat_ofNat] at ht hsuf_len
                      rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
                    sym_steps; sym_branch hne_len1
                    · sep_rw [Entails.of_eq hb0_split]; sym_step; sym_step; sym_step; sym_step; sym_step
                      by_cases hb43 : b0 = 0x2b#8
                      · subst hb43
                        have hsub_plus : BitVec.ofNat 64 (0x2b#8 :: b1 :: rest').length - 1#64 =
                            BitVec.ofNat 64 (b1 :: rest').length := by
                          clear hphys hslots; simp only [List.length_cons] at hsuf_len ⊢; bv_omega
                        refine reaches_inspect_regs fun rbD hrbD => Reaches.mono_pre
                          (by dsimp only [AddrStackProp]; sep_frame)
                          (h_digits_c4 rbD (b1 :: rest') ((rb.x1 + BitVec.ofNat 64 (idx + 1)) + 1#64)
                            (by simp) (by simp) (by clear hphys hslots; simp at hsuf_len ⊢; bv_omega)
                            (by rw [parseDeviceIdBytes_cons2]; rfl) (by rw [hrbD]) (by rw [hrbD]; simp)
                            (by rw [hrbD]; simpa using hsub_plus) (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD])
                            (by rw [hrbD]) (by rw [hrbD]; exact hsav_sid.step) [0x2b#8] rfl rfl)
                      · refine reaches_inspect_regs fun rbD hrbD => ?_
                        sep_rw [Entails.of_eq hb0_split.symm]
                        exact Reaches.mono_pre (by dsimp only [AddrStackProp]; simp only [ptsTo_nil]; sep_frame)
                          (h_digits_c4 rbD (b0 :: b1 :: rest') (rb.x1 + BitVec.ofNat 64 (idx + 1))
                            (by simp) (Nat.le_refl _) (by clear hphys hslots; simp at hsuf_len ⊢; bv_omega)
                            (by rw [parseDeviceIdBytes_cons2]; simp only [hb43, ↓reduceIte])
                            (by rw [hrbD]) (by rw [hrbD, zext32_bne43_of_ne hb43]; simp)
                            (by rw [hrbD, zext32_bne43_of_ne hb43]; simp) (by rw [hrbD]) (by rw [hrbD])
                            (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD]; exact hsav_sid.step) [] rfl (by simp))
                    · simp only [bne_eq_false_iff_eq] at hne_len1; exact (hlen_ge2 hne_len1).elim

end LibsignalBinary.Proofs.Cli.ParseFmt
