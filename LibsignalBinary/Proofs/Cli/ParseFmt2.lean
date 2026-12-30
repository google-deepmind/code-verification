/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresDecimalDecomp

/-!
# Minimal-Context `do_reserve_and_handle` & `stores::decimal` (`Cli.ParseFmt2`)

Proves `0-sorry` layout-independent contracts for `LibsignalBinary`:
1. `cli_do_reserve_fresh_code_ok` & `cli_do_reserve_grow_code_ok` under minimal `CodeAtomLoaded` hyps,
2. `stores_decimal_code_ok`, `stores_decimal_atom_ok`, & `stores_decimal_stores_atom_ok` (`48i`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches MachineRegs ptsTo ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsTo_uninit_of_full bupd_intro bupd_frame_r sepExists_intro sepExists_elim
  sepConj_mono_left pure_sepConj_elim_left pure_sepConj_intro_left regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rawVecGrowCapGen doReserveFreshSpec doReserveGrowSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseAlloc (unifiedDoReserveFreshSpec unifiedDoReserveGrowSpec cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_STEP_PHYS IO_STEP_SLOTS mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_le_nine decimalBytes_gt_nine decimalBytes_length_le_of_lt_pow10 CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS decimalSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom)
open ProofLib.V4 (SymId Val)
open ProofLib.Core.V5 (MidProg MidFn)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ProgLinked Arm64ExtSound arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0)
open GeneratedLean.VDec.CliV5StoresDecimalDecomp (cliStoresDecimal_ccTable
  cliStoresDecimal_hints cliStoresDecimal_l2 cliStoresDecimal_lowerSoundWith)

abbrev decimalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
abbrev cliFinishGrowAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDoReserveAtom := rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Minimal-Context `do_reserve_and_handle` & Shared Framing Helpers -/

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega
theorem bit63_false_of_lt_pow63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow h]

theorem ofNat64_ne_zero {n : Nat} (hpos : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact hpos ht

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  simpa [ptsToU64] using (ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by change 8 + 8 ≤ 2 ^ 64; decide)).symm

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] theorem readSlice_8_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] theorem word64_leBytes64 (b : BitVec 64) : word64OfBytesLE (leBytes64 b) 0 = b :=
  AtomSep.Pure.word64OfBytesLE_leBytes64 b
@[local simp] theorem le128_w128_pair (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0)
    (by change 0 + 16 ≤ 16; decide)
@[local simp] theorem le128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := AtomSep.Pure.leBytes128_append hi lo

theorem reaches_forget_sret24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p a b c : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ ptsToU64 (p + 16#64) .full c) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  have h24 : (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ ptsToU64 (p + 16#64) .full c) =
      ptsTo p .full ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c) (by change 16 + 8 ≤ 2 ^ 64; decide)
    simpa [ptsToU64] using h.symm
  refine Reaches.bupd_left (Entails.trans hperm ?_) hk
  rw [h24]
  have hp := ptsTo_uninit_of_full p ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c)
  change _ ⊢ |==> ptsToUninit p 24 at hp
  exact Entails.trans (sepConj_mono_left R hp) (bupd_frame_r _ R)

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl_rt : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl_rt hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl_rt hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl_rt hrt hm)

theorem cli_do_reserve_fresh_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_do_reserve_fresh_code_gen_ok (mkMallocngCliAlloc m hpl_rt hrt hm)
    selfPtr oldPtr elemAlign elemSize physAvail slotsAvail hpl_rt hno_ven hdr hfg hrt

theorem cli_do_reserve_grow_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_do_reserve_grow_code_gen_ok (mkMallocngCliAlloc m hpl_rt hrt hm)
    selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail hno_ven hdr hfg

/-! ## 2. `libsignal_cli::stores::decimal` (`decimalAtom`, `48i`) -/

private def decCap (n : Nat) : Nat := if n < 10 ^ 8 then 8 else 16
@[expose] def decPhysGen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (n : Nat) : Nat :=
  if n < 10 ^ 8 then A.allocPhys 8 else A.allocPhys 8 + A.reallocPhys 16
@[expose] def decSlotsGen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (n : Nat) : Nat :=
  if n < 10 ^ 8 then A.allocSlots 8 else A.allocSlots 8 + A.reallocSlots 16

@[expose] def unifiedDecimalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 912 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      decPhysGen A id.toNat ≤ physAvail ∧ decSlotsGen A id.toNat ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full (decimalBytes id.toNat) ∗
    A.Heap (physAvail - decPhysGen A id.toNat) (slotsAvail - decSlotsGen A id.toNat)

#derive_abi_frames unifiedDecimalSpec

private theorem decimalBytes_length_eq :
    ∀ (k n : Nat), 10 ^ k ≤ n → n < 10 ^ (k + 1) → (decimalBytes n).length = k + 1
  | 0, n, _, hlt => by rw [decimalBytes_le_nine (by omega)]; rfl
  | k + 1, n, hge, hlt => by
    have hgt9 : 9 < n := by have : 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (by omega) 10; omega
    rw [decimalBytes_gt_nine hgt9, List.length_append, List.length_singleton,
      decimalBytes_length_eq k (n / 10)
        (by rw [Nat.pow_succ] at hge; omega) (by rw [Nat.pow_succ] at hlt; omega)]

private abbrev decSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decimalAtom.id
  | 1 => pl.atomAddr cliDoReserveAtom.id
  | _ => pl.atomAddr decimalAtom.id

private abbrev decRegsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | _ => default

private abbrev decGprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (decRegsOfGpr xs)

private abbrev decGprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (decRegsOfGpr xs) (decRegsOfGpr rs)

private theorem dec_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hno_ven : ∀ id off, pl.veneerAt id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded decimalAtom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r _ _ => hno_ven decimalAtom.id r.offset)

private theorem dec_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (maxCallee : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hSymEq : ext.symAddr = decSymAddr pl) (hCcEq : ext.callConvs = cliStoresDecimal_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee)
    (hS2 : stackOf 2 = 80 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := cliStoresDecimal_l2, cc := 0,
          abPred := FrameChunksAbLayout 80 cliStoresDecimal_hints.chunks })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS2]
  refine cliStoresDecimal_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => stackOf d.sym) hcode (dec_veneers_loaded hno_ven) ?_ ?_
  · intro d hd
    simp only [cliStoresDecimal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> dsimp only <;> assumption
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliStoresDecimal_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [← hCcEq] at hLook
    rcases hmem with rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      have hFn := hCalls 0 0 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn
      refine ⟨rfl, ?_⟩
      simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, decSymAddr] using hFn
    · dsimp only at hLook hSig hCall ⊢
      have hFn := hCalls 1 1 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn
      refine ⟨rfl, ?_⟩
      have hid : cliDoReserveAtom.id =
          LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId := rfl
      simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, decSymAddr, hid] using hFn

private theorem ab32_plus8_bnd {a : BitVec 64} (h32 : a.toNat + 32 ≤ 2 ^ 64) :
    (a + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (a + 8#64).toNat + 16 ≤ 2 ^ 64 := by
  have hadd : (a + 8#64).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add]; change (a.toNat + 8) % 2 ^ 64 = a.toNat + 8
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem dec_div10_bv (id : BitVec 32) :
    (BitVec.zeroExtend 64 id * 0xcccccccd#64) >>> 35 = BitVec.ofNat 64 (id.toNat / 10) := by
  have hn : id.toNat < 4294967296 := id.isLt
  have hz : (BitVec.zeroExtend 64 id).toNat = id.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega : id.toNat < 2 ^ 64)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hz, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  change ((id.toNat * 3435973837) % 2 ^ 64) / 34359738368 = (id.toNat / 10) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem dec_digit_byte (id : BitVec 32) :
    BitVec.truncate 8
      ((id - BitVec.truncate 32 ((BitVec.zeroExtend 64 id * 0xcccccccd#64) >>> 35) * 10#32) ||| 48#32) =
    0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10) := by
  rw [dec_div10_bv id]
  have hdiv_lt : id.toNat / 10 < 2 ^ 32 := by have := id.isLt; omega
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 (id.toNat / 10)) = BitVec.ofNat 32 (id.toNat / 10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  rw [htr]
  have hsub : id - BitVec.ofNat 32 (id.toNat / 10) * 10#32 = BitVec.ofNat 32 (id.toNat % 10) := by
    apply BitVec.eq_of_toNat_eq
    have := id.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : id.toNat / 10 * 10 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : id.toNat % 10 < 2 ^ 32)]
    omega
  rw [hsub]
  have htr_or : BitVec.truncate 8 (BitVec.ofNat 32 (id.toNat % 10) ||| 48#32) =
      BitVec.truncate 8 (BitVec.ofNat 32 (id.toNat % 10)) ||| 0x30#8 := by
    ext i hi; simp
  rw [htr_or, BitVec.or_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private def decimalExactSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (k : Nat) (sretPtr : BitVec 64)
    (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 * (k + 1) + 112 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      id.toNat < 10 ^ (k + 1) ∧ decPhysGen A id.toNat ≤ physAvail ∧ decSlotsGen A id.toNat ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let n := id.toNat; let bs := decimalBytes n; let cap := decCap n
    ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ A.Block bufPtr cap ∗
      A.Heap (physAvail - decPhysGen A n) (slotsAvail - decSlotsGen A n)

private theorem decimal_base_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h16 : 16 ≤ A.maxReq)
    (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalExactSpec A 0 sretPtr id physAvail slotsAvail) := by
  let maxCallee := 112 + max 64 (max A.allocStackNeed A.reallocStackNeed)
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 112 + A.allocStackNeed
    | _ => 80 + maxCallee
  let mkDrSpec (selfPtr : BitVec 64) :=
    unifiedDoReserveFreshSpec A selfPtr 1#64 1 1 physAvail slotsAvail
  let mkDrV4 (selfPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    mkV4GprSpec 1 5 0 (decGprPre (mkDrSpec selfPtr)) (decGprPost (mkDrSpec selfPtr))
  let ext : Arm64EnvCtx :=
    { symAddr := decSymAddr pl
      callConvs := cliStoresDecimal_ccTable
      calls := fun s cId sp => s = 1 ∧ cId = 1 ∧ ∃ selfPtr, sp = mkDrV4 selfPtr
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, selfPtr, rfl⟩
    have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj hLook.symm
    subst hcc
    have hsig : sig = AtomSep.ABI.V2.CallSig.c 5 0 (112 + A.allocStackNeed) .sysv :=
      Option.some.inj hSig.symm
    subst hsig
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
      (fun _ => by dsimp only [decGprPre, mkDrSpec, unifiedDoReserveFreshSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [decGprPost, mkDrSpec, unifiedDoReserveFreshSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (cli_do_reserve_fresh_code_gen_ok A selfPtr 1#64 1 1 physAvail slotsAvail
        hpl_rt hno_ven hdr hfg hrt)
  have hLinked := dec_prog_linked maxCallee hno_ven hcode rfl rfl hExt
    (Nat.zero_le _) (by change 112 + A.allocStackNeed ≤ maxCallee; dsimp only [maxCallee]; omega) rfl
  let targetSpec := decimalExactSpec A 0 sretPtr id physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 0) (tp := 0#64)
    hLinked rfl (by
      change 80 + maxCallee ≤ 80 * (0 + 1) + 112 + max 64 (max A.allocStackNeed A.reallocStackNeed)
      dsimp only [maxCallee]; omega)
    (decGprPre targetSpec) (decGprPost targetSpec)
    (fun _ => by dsimp only [decGprPre, targetSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [decGprPost, targetSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  refine Entails.trans (by sep_cancel : (ctx ∗ decGprPre targetSpec [x0, x1]) ⊢ decGprPre targetSpec [x0, x1]) ?_
  dsimp only [decGprPre, decGprPost, targetSpec, decimalExactSpec, decRegsOfGpr]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret24, hid10, hphys, hslots⟩ => ?_
  subst x0
  have hn_lt10 : id.toNat < 10 := by simpa using hid10
  have hn_lt8 : id.toNat < 10 ^ 8 := by omega
  dsimp only [decCap, decPhysGen, decSlotsGen] at hphys hslots ⊢
  simp only [hn_lt8, ↓reduceIte, decimalBytes_le_nine (by omega : id.toNat ≤ 9),
    List.length_singleton] at hphys hslots ⊢
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 16, 8]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) => ?_)
  have ⟨hs_bnd24, hs_bnd16⟩ := ab32_plus8_bnd hab32
  prog_branch_true by rw [hx1, BitVec.ule, decide_eq_true_eq]; change id.toNat ≤ 9; omega
  prog_steps_block; prog_enter; prog_steps_block
  have h128_01 : ptsTo (ab 0 + 8#64) .full (leBytes128 18446744073709551616#128) =
      (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full 1#64) := by
    have hle : leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 1#64 := by decide
    rw [hle, ← ptsToU64_pair_eq]; simp [BitVec.add_assoc]
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, 0#64, 1#64, 1#64, 1#64])
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ ptsToUninit sretPtr 24)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by simp [ProofLib.V4.envGetList]) rfl
    (by
      dsimp only [decGprPre, mkDrSpec, unifiedDoReserveFreshSpec, decRegsOfGpr]
      have hcap8 : rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) = 8 := by decide
      rw [hcap8, Nat.one_mul]
      simp only [ProofLib.V4.Val.encodeLE, h128_01, ptsToU64, BitVec.add_assoc]
      dsimp only [ptsToU64] at *
      sep_cancel
      exact ⟨trivial, hs_bnd16, trivial, trivial, by decide, by decide, by decide, by omega, hphys, hslots⟩)
    ?_
  dsimp only [decGprPost, mkDrSpec, unifiedDoReserveFreshSpec, decRegsOfGpr]
  have hcap8 : rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) = 8 := by decide
  simp only [hcap8, Nat.one_mul, BitVec.add_assoc]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  have hp_pair : (ptsToU64 (ab 0 + 8#64) .full 8#64 ∗ ptsToU64 (ab 0 + 16#64) .full newPtr) =
      ptsTo (ab 0 + 8#64) .full (leBytes64 8#64 ++ leBytes64 newPtr) := by
    simpa [BitVec.add_assoc] using ptsToU64_pair_eq (ab 0 + 8#64) 8#64 newPtr
  have hsret_split : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
  have hbuf_split : ptsToUninit newPtr 8 = (ptsToUninit newPtr 1 ∗ ptsToUninit (newPtr + 1#64) 7) :=
    ptsToUninit_add (addr := newPtr) (m := 1) (n := 7) (by decide)
  refine Entails.trans (by rw [hsret_split, hbuf_split, ← hp_pair]; sep_perm : _ ⊢
    ptsTo (ab 0 + 8#64) .full (leBytes64 8#64 ++ leBytes64 newPtr) ∗
    ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
    ptsToUninit newPtr 1 ∗ ptsToUninit (newPtr + 1#64) 7 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
    A.Block newPtr 8 ∗ A.Heap (physAvail - A.allocPhys 8) (slotsAvail - A.allocSlots 8)) ?_
  prog_steps 5
  refine Entails.trans (by rw [← hp_pair]; sep_perm) ?_
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, decGprPost, decRegsOfGpr]
  simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE, hx1, dec_digit_byte,
    Nat.mod_eq_of_lt hn_lt10, le128_w128_pair, ← ptsToU64_pair_eq]
  prog_alloca_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ (by dsimp only [ptsToU64]; sep_cancel)

private theorem decimal_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h16 : 16 ≤ A.maxReq) (k : Nat) (hk_le : k + 1 ≤ 9)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (ih0 : ∀ sretPtr id pa sa,
      AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec A 0 sretPtr id pa sa))
    (ih : ∀ sretPtr id pa sa,
      AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec A k sretPtr id pa sa))
    (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalExactSpec A (k + 1) sretPtr id physAvail slotsAvail) := by
  by_cases hid9 : id.toNat ≤ 9
  · refine AbiCallOk.conseq (spec := decimalExactSpec A 0 sretPtr id physAvail slotsAvail)
      (by dsimp [decimalExactSpec]; omega)
      (fun _ => by
        dsimp only [decimalExactSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by omega, h5, h6⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (ih0 sretPtr id physAvail slotsAvail)
  · let maxCallee := 80 * (k + 1) + 112 + max 64 (max A.allocStackNeed A.reallocStackNeed)
    let stackOf : SymId → Nat
      | 0 => maxCallee
      | 1 => 112 + A.reallocStackNeed
      | _ => 80 + maxCallee
    let mkRecSpec (sp : BitVec 64) (qid : BitVec 32) := decimalExactSpec A k sp qid physAvail slotsAvail
    let mkRecV4 (sp : BitVec 64) (qid : BitVec 32) : ProofLib.V4.V4CallSpec SepProp :=
      mkV4GprSpec 0 2 0 (decGprPre (mkRecSpec sp qid)) (decGprPost (mkRecSpec sp qid))
    let mkGrowSpec (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) :=
      unifiedDoReserveGrowSpec A selfPtr oldPtr 1 1 8 bs pa sa
    let mkGrowV4 (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) :
        ProofLib.V4.V4CallSpec SepProp :=
      mkV4GprSpec 1 5 0 (decGprPre (mkGrowSpec selfPtr oldPtr bs pa sa))
        (decGprPost (mkGrowSpec selfPtr oldPtr bs pa sa))
    let ext : Arm64EnvCtx :=
      { symAddr := decSymAddr pl
        callConvs := cliStoresDecimal_ccTable
        calls := fun s cId sp =>
          (s = 0 ∧ cId = 0 ∧ ∃ ptr qid, sp = mkRecV4 ptr qid) ∨
          (s = 1 ∧ cId = 1 ∧ ∃ selfPtr oldPtr bs pa sa, sp = mkGrowV4 selfPtr oldPtr bs pa sa)
        callsInd := fun _ _ _ => False }
    have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
      intro s cId cc sig sp hCall hLook hSig
      rcases hCall with ⟨rfl, rfl, ptr, qid, rfl⟩ | ⟨rfl, rfl, selfPtr, oldPtr, bs, pa, sa, rfl⟩
      · have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false := Option.some.inj hLook.symm
        subst hcc
        have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 0 maxCallee .sysv := Option.some.inj hSig.symm
        subst hsig
        exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun _ => by dsimp only [decGprPre, mkRecSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => by dsimp only [decGprPost, mkRecSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
          (ih ptr qid physAvail slotsAvail)
      · have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj hLook.symm
        subst hcc
        have hsig : sig = AtomSep.ABI.V2.CallSig.c 5 0 (112 + A.reallocStackNeed) .sysv :=
          Option.some.inj hSig.symm
        subst hsig
        exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun _ => by dsimp only [decGprPre, mkGrowSpec, unifiedDoReserveGrowSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => by dsimp only [decGprPost, mkGrowSpec, unifiedDoReserveGrowSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
          (cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr 1 1 8 bs pa sa hno_ven hdr hfg)
    have hLinked := dec_prog_linked maxCallee hno_ven hcode rfl rfl hExt
      (Nat.le_refl _) (by change 112 + A.reallocStackNeed ≤ maxCallee; dsimp only [maxCallee]; omega) rfl
    let targetSpec := decimalExactSpec A (k + 1) sretPtr id physAvail slotsAvail
    refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 0) (tp := 0#64)
      hLinked rfl (by
        change 80 + maxCallee ≤ 80 * (k + 2) + 112 + max 64 (max A.allocStackNeed A.reallocStackNeed)
        dsimp only [maxCallee]; omega)
      (decGprPre targetSpec) (decGprPost targetSpec)
      (fun _ => by dsimp only [decGprPre, targetSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp only [decGprPost, targetSpec, decimalExactSpec, decRegsOfGpr, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl) ?_
    intro xs hlen
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    refine Entails.trans (by sep_cancel : (ctx ∗ decGprPre targetSpec [x0, x1]) ⊢ decGprPre targetSpec [x0, x1]) ?_
    dsimp only [decGprPre, decGprPost, targetSpec, decimalExactSpec, decRegsOfGpr]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret24, hid_pow, hphys, hslots⟩ => ?_
    subst x0
    have hn_gt9 : 9 < id.toNat := by omega
    have hn_u32 : id.toNat < 2 ^ 32 := id.isLt
    have hq_lt : id.toNat / 10 < 10 ^ (k + 1) := by rw [Nat.pow_succ] at hid_pow; omega
    let qId : BitVec 32 := BitVec.ofNat 32 (id.toNat / 10)
    have hq_nat : qId.toNat = id.toNat / 10 := by
      dsimp [qId]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hphys_q : decPhysGen A qId.toNat ≤ physAvail := by
      rw [hq_nat]; dsimp [decPhysGen] at hphys ⊢; split <;> split at hphys <;> omega
    have hslots_q : decSlotsGen A qId.toNat ≤ slotsAvail := by
      rw [hq_nat]; dsimp [decSlotsGen] at hslots ⊢; split <;> split at hslots <;> omega
    prog_inline; intro ab _
    prog_alloca_split (ab 0) into [8, 24]
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) => ?_)
    have ⟨hs_bnd24, hs_bnd16⟩ := ab32_plus8_bnd hab32
    prog_branch_false by rw [hx1, BitVec.ule, decide_eq_false_iff_not]; change ¬(id.toNat ≤ 9); omega
    prog_steps_block
    have hdiv_arg : (BitVec.zeroExtend 64 (BitVec.truncate 32 x1) * 0xcccccccd#64) >>> 35 =
        BitVec.ofNat 64 (id.toNat / 10) := by
      rw [hx1, dec_div10_bv]
    have hq_tr : (BitVec.ofNat 64 (id.toNat / 10)).truncate 32 = qId := by
      dsimp [qId]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 (id.toNat / 10)])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 24)
      rfl (Or.inl ⟨rfl, rfl, ab 0 + 8#64, qId, rfl⟩)
      (by simp [ProofLib.V4.envGetList, hdiv_arg]) rfl
      (by
        dsimp only [decGprPre, mkRecSpec, decimalExactSpec, decRegsOfGpr]
        sep_cancel
        exact ⟨rfl, hq_tr, hs_bnd24, by rw [hq_nat]; exact hq_lt, hphys_q, hslots_q⟩)
      ?_
    dsimp only [decGprPost, mkRecSpec, decimalExactSpec, decRegsOfGpr]
    rw [hq_nat, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun bufPtr => ?_
    refine entails_pure_left_pair fun ⟨hbp_ne, hbp_bnd⟩ => ?_
    simp only [BitVec.add_assoc]
    prog_steps_block
    let bs0 := decimalBytes (id.toNat / 10)
    have hbs0_le10 : bs0.length ≤ 10 := decimalBytes_length_le_of_lt_pow10 9 _ (by omega)
    have hdig_eq : decimalBytes id.toNat = bs0 ++ [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)] :=
      decimalBytes_gt_nine hn_gt9
    by_cases hgrow : 10 ^ 8 ≤ id.toNat ∧ id.toNat < 10 ^ 9
    · have hq_lt8 : id.toNat / 10 < 10 ^ 8 := by omega
      have hq_ge7 : 10 ^ 7 ≤ id.toNat / 10 := by omega
      have hbs0_len8 : (decimalBytes (id.toNat / 10)).length = 8 := decimalBytes_length_eq 7 _ hq_ge7 hq_lt8
      have hn_nlt8 : ¬(id.toNat < 10 ^ 8) := by omega
      dsimp only [bs0, decCap, decPhysGen, decSlotsGen] at hbp_bnd hphys hslots hdig_eq ⊢
      simp only [hq_lt8, hn_nlt8, hbs0_len8, ↓reduceIte] at hbp_bnd hphys hslots ⊢
      prog_branch_true by decide
      prog_steps_block
      have hcap16 : rawVecGrowCapGen 1 8 ((8#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) = 16 := by decide
      refine wpProgOps_call_ext_gpr0
        (xs := [ab 0 + 8#64, 8#64, 1#64, 1#64, 1#64])
        (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full 8#64 ∗ ptsToUninit sretPtr 24)
        rfl (Or.inr ⟨rfl, rfl, ab 0 + 8#64, bufPtr, decimalBytes (id.toNat / 10),
          physAvail - A.allocPhys 8, slotsAvail - A.allocSlots 8, rfl⟩)
        (by simp [ProofLib.V4.envGetList]) rfl
        (by
          dsimp only [decGprPre, mkGrowSpec, unifiedDoReserveGrowSpec, decRegsOfGpr]
          rw [hcap16, Nat.one_mul, Nat.one_mul, hbs0_len8]
          simp only [BitVec.add_assoc]
          sep_cancel
          exact ⟨trivial, hs_bnd16, trivial, trivial, by decide, by decide, by decide, by decide, hbp_ne, by decide, h16, by omega, by omega⟩)
        ?_
      dsimp only [decGprPost, mkGrowSpec, unifiedDoReserveGrowSpec, decRegsOfGpr]
      rw [hcap16, Nat.one_mul, Nat.one_mul, hbs0_len8]
      simp only [BitVec.add_assoc]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
      refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
      have hp_pair : (ptsToU64 (ab 0 + 8#64) .full 16#64 ∗ ptsToU64 (ab 0 + 16#64) .full newPtr) =
          ptsTo (ab 0 + 8#64) .full (leBytes64 16#64 ++ leBytes64 newPtr) := by
        simpa [BitVec.add_assoc] using ptsToU64_pair_eq (ab 0 + 8#64) 16#64 newPtr
      have hsret_split : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
      have hbuf_split : ptsToUninit (newPtr + 8#64) (16 - 8) =
          (ptsToUninit (newPtr + 8#64) 1 ∗ ptsToUninit (newPtr + 8#64 + 1#64) 7) :=
        ptsToUninit_add (addr := newPtr + 8#64) (m := 1) (n := 7) (by decide)
      refine Entails.trans (by rw [hsret_split, hbuf_split, ← hp_pair]; sep_perm : _ ⊢
        ptsTo (ab 0 + 8#64) .full (leBytes64 16#64 ++ leBytes64 newPtr) ∗
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
        ptsTo newPtr .full (decimalBytes (id.toNat / 10)) ∗
        ptsToUninit (newPtr + 8#64) 1 ∗ ptsToUninit (newPtr + 8#64 + 1#64) 7 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full 8#64 ∗
        A.Block newPtr 16 ∗
        A.Heap (physAvail - A.allocPhys 8 - A.reallocPhys 16 + A.freeRefund 8)
          (slotsAvail - A.allocSlots 8 - A.reallocSlots 16)) ?_
      prog_steps 5
      refine Entails.trans (by rw [← hp_pair]; sep_perm) ?_
      prog_steps_block
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, decGprPost, decRegsOfGpr]
      simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE, hx1, dec_digit_byte,
        le128_w128_pair, ← ptsToU64_pair_eq]
      have hjoin_bs :
          (ptsTo newPtr .full (decimalBytes (id.toNat / 10)) ∗
            ptsTo (newPtr + 8#64) .full [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
            ptsTo newPtr .full (decimalBytes id.toNat) := by
        rw [hdig_eq, ptsTo_append (by simp [hbs0_len8]), hbs0_len8]
      have hlen9 : (decimalBytes id.toNat).length = 9 := by simp [hdig_eq, hbs0_len8]
      rw [hlen9]
      have hheap_ref :
          A.Heap (physAvail - A.allocPhys 8 - A.reallocPhys 16 + A.freeRefund 8)
            (slotsAvail - A.allocSlots 8 - A.reallocSlots 16) ⊢
          A.Heap (physAvail - (A.allocPhys 8 + A.reallocPhys 16))
            (slotsAvail - (A.allocSlots 8 + A.reallocSlots 16)) :=
        A.Heap_mono (by omega) (by omega)
      prog_alloca_reclaim
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ ?_
      rw [show (newPtr + 8#64 + 1#64 : BitVec 64) = newPtr + 9#64 by bv_omega]
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        (ptsTo newPtr .full (decimalBytes (id.toNat / 10)) ∗
          ptsTo (newPtr + 8#64) .full [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) ∗
        A.Heap (physAvail - A.allocPhys 8 - A.reallocPhys 16 + A.freeRefund 8)
          (slotsAvail - A.allocSlots 8 - A.reallocSlots 16) ∗
        (ptsToU64 sretPtr .full 16#64 ∗ ptsToU64 (sretPtr + 8#64) .full newPtr ∗
          ptsToU64 (sretPtr + 16#64) .full 9#64 ∗ ptsToUninit (newPtr + 9#64) 7 ∗ A.Block newPtr 16)) ?_
      rw [hjoin_bs]
      exact Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hheap_ref Entails.rfl)) (by sep_perm)
    · have hcap_eq : decCap (id.toNat / 10) = decCap id.toNat ∧
          decPhysGen A (id.toNat / 10) = decPhysGen A id.toNat ∧
          decSlotsGen A (id.toNat / 10) = decSlotsGen A id.toNat ∧
          bs0.length + 1 ≤ decCap (id.toNat / 10) := by
        by_cases hlt8 : id.toNat < 10 ^ 8
        · have hq8 : id.toNat / 10 < 10 ^ 8 := by omega
          have hle7 : bs0.length ≤ 7 := decimalBytes_length_le_of_lt_pow10 6 _ (by omega)
          dsimp only [decCap, decPhysGen, decSlotsGen]; simp only [hlt8, hq8, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, by omega⟩
        · have hnq8 : ¬(id.toNat / 10 < 10 ^ 8) := by omega
          have hle9 : bs0.length ≤ 9 := decimalBytes_length_le_of_lt_pow10 8 _ (by omega)
          dsimp only [decCap, decPhysGen, decSlotsGen]; simp only [hlt8, hnq8, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, by omega⟩
      rcases hcap_eq with ⟨hc_eq, hp_eq, hs_eq, hbs0_lt_cap⟩
      rw [hc_eq] at hbp_bnd hbs0_lt_cap ⊢; rw [hp_eq, hs_eq]
      have hcap_8_16 : decCap id.toNat = 8 ∨ decCap id.toNat = 16 := by dsimp [decCap]; split <;> omega
      dsimp only [bs0] at hbs0_le10 hbs0_lt_cap hdig_eq ⊢
      generalize hce : decCap id.toNat = capN at hcap_8_16 hbp_bnd hbs0_lt_cap ⊢
      prog_branch_false by
        rw [beq_eq_false_iff_ne]
        intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capN < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (decimalBytes (id.toNat / 10)).length < 2 ^ 64)] at ht; omega
      have hp_pair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (ab 0 + 16#64) .full bufPtr) =
          ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 capN) ++ leBytes64 bufPtr) := by
        simpa [BitVec.add_assoc] using ptsToU64_pair_eq (ab 0 + 8#64) (BitVec.ofNat 64 capN) bufPtr
      have hsret_split : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)
      have hbuf_split : ptsToUninit (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
          (capN - (decimalBytes (id.toNat / 10)).length) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64)
            (capN - ((decimalBytes (id.toNat / 10)).length + 1))) := by
        rw [show capN - (decimalBytes (id.toNat / 10)).length =
            1 + (capN - ((decimalBytes (id.toNat / 10)).length + 1)) by omega]
        exact ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
          (m := 1) (by omega)
      refine Entails.trans (by rw [hsret_split, hbuf_split, ← hp_pair]; sep_perm : _ ⊢
        ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 capN) ++ leBytes64 bufPtr) ∗
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
        ptsTo bufPtr .full (decimalBytes (id.toNat / 10)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) 1 ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64)
          (capN - ((decimalBytes (id.toNat / 10)).length + 1)) ∗
        ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) ∗
        A.Block bufPtr capN ∗ A.Heap (physAvail - decPhysGen A id.toNat) (slotsAvail - decSlotsGen A id.toNat)) ?_
      prog_steps 3
      refine Entails.trans (by rw [← hp_pair]; sep_perm) ?_
      prog_steps_block
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, decGprPost, decRegsOfGpr]
      simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE, hx1, dec_digit_byte,
        le128_w128_pair, ← ptsToU64_pair_eq]
      have hjoin_bs :
          (ptsTo bufPtr .full (decimalBytes (id.toNat / 10)) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) .full
              [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
            ptsTo bufPtr .full (decimalBytes id.toNat) := by
        rw [hdig_eq, ptsTo_append (by simp; omega)]
      have hlen_succ : (decimalBytes id.toNat).length = (decimalBytes (id.toNat / 10)).length + 1 := by
        simp [hdig_eq]
      have hbv_succ : BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64 =
          BitVec.ofNat 64 (decimalBytes id.toNat).length := by
        rw [hlen_succ]; bv_omega
      rw [hbv_succ, hlen_succ]
      have hbuf_addr : bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64 =
          bufPtr + BitVec.ofNat 64 ((decimalBytes (id.toNat / 10)).length + 1) := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [hbuf_addr]
      prog_alloca_reclaim
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hbp_ne, by omega⟩ ?_
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        (ptsTo bufPtr .full (decimalBytes (id.toNat / 10)) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) .full
            [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 ((decimalBytes (id.toNat / 10)).length + 1)) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((decimalBytes (id.toNat / 10)).length + 1))
            (capN - ((decimalBytes (id.toNat / 10)).length + 1)) ∗
          A.Block bufPtr capN ∗
          A.Heap (physAvail - decPhysGen A id.toNat) (slotsAvail - decSlotsGen A id.toNat))) ?_
      rw [hjoin_bs]; sep_perm

private theorem decimal_bounded_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx) (h16 : 16 ≤ A.maxReq)
    (k : Nat) (hk_le : k ≤ 9)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ∀ sretPtr id pa sa, AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec A k sretPtr id pa sa) := by
  induction k with
  | zero => intro s i p a; exact decimal_base_ok A h16 s i p a hpl_rt hno_ven hcode hdr hfg hrt
  | succ j ih =>
    intro s i p a; exact decimal_step_ok A h16 j hk_le hno_ven hcode hdr hfg
      (fun s i p a => decimal_base_ok A h16 s i p a hpl_rt hno_ven hcode hdr hfg hrt) (ih (by omega)) s i p a


theorem stores_decimal_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx) (h16 : 16 ≤ A.maxReq)
    (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (unifiedDecimalSpec A sretPtr id physAvail slotsAvail) := by
  by_cases hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64
  · refine AbiCallOk.conseq (spec := decimalExactSpec A 9 sretPtr id physAvail slotsAvail)
      (by dsimp [decimalExactSpec, unifiedDecimalSpec]; omega)
      (fun _ => by
        dsimp only [unifiedDecimalSpec, decimalExactSpec]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by have := id.isLt; omega, hp, hs⟩ Entails.rfl)
      (fun _ _ => ?_)
      (decimal_bounded_ok A h16 9 (by decide) hpl_rt hno_ven hcode hdr hfg hrt sretPtr id physAvail slotsAvail)
    dsimp only [decimalExactSpec, unifiedDecimalSpec, RustVecU8Own]
    refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hbp_ne, hbp_bnd⟩ => ?_
    have hlen_le : (decimalBytes id.toNat).length ≤ decCap id.toNat := by
      by_cases h8 : id.toNat < 10 ^ 8
      · have := decimalBytes_length_le_of_lt_pow10 7 id.toNat h8; dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
      · have := decimalBytes_length_le_of_lt_pow10 9 id.toNat (by have := id.isLt; omega)
        dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
    have hc_pos : decCap id.toNat ≠ 0 := by dsimp [decCap]; split <;> decide
    have hc_63 : decCap id.toNat < 2 ^ 63 := by dsimp [decCap]; split <;> decide
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ (decCap id.toNat))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hc_pos, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hsret24, hlen_le, hc_63, hbp_ne, hbp_bnd⟩ (by sep_cancel)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [unifiedDecimalSpec]; exact reaches_pull_pure_4 fun ⟨_, _, hs, _, _⟩ => (hsret24 hs).elim

theorem stores_decimal_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) := by
  let A := mkMallocngCliAlloc m hpl_rt hrt hm
  have hp_le : decPhysGen A id.toNat ≤ DECIMAL_PHYS := by
    dsimp [decPhysGen, DECIMAL_PHYS, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
    have : mallocPhysCost 8 + reallocPhysCost 16 ≤ IO_STEP_PHYS := by
      dsimp [mallocPhysCost, reallocPhysCost, IO_STEP_PHYS]; decide
    split <;> omega
  have hs_le : decSlotsGen A id.toNat ≤ DECIMAL_SLOTS := by
    dsimp [decSlotsGen, DECIMAL_SLOTS, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
    have := mallocSlotsCost_le_io_step 8; have := reallocSlotsCost_le_io_step 16; split <;> omega
  refine AbiCallOk.conseq (spec := unifiedDecimalSpec A sretPtr id physAvail slotsAvail)
    (by dsimp [unifiedDecimalSpec, decimalSpec, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
        change 912 + max 64 (max m.mallocStackNeed (max 64 m.reallocStackNeed)) ≤
          960 + max 64 (max m.mallocStackNeed m.reallocStackNeed); omega)
    (fun _ => by
      dsimp only [decimalSpec, unifiedDecimalSpec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [decimalSpec, unifiedDecimalSpec]
      exact AtomSep.sepConj_mono_right _ (A.Heap_mono (by omega) (by omega)))
    (stores_decimal_code_gen_ok A (by dsimp [A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
      sretPtr id physAvail slotsAvail hpl_rt hno_ven hcode hdr hfg hrt)

theorem stores_decimal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_code_ok m sretPtr id physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem stores_decimal_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  exact stores_decimal_code_ok m sretPtr id physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmt2
