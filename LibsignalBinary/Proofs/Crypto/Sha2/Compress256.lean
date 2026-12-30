/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw
import ProofLib.Arm64.V5
import GeneratedLean.VDec.Sha2V5Compress256Decomp

/-!
# `AbiCallOk` Verification of `sha2::sha256::compress256` (`Compress256`)

Proves layout-independent hardware `AbiCallOk` contracts (`compress256_hw_atom_ok` and
`compress256_sym_ok`) for `_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256` in
`GeneratedLean.CryptoAtoms`, dispatching through `cpufeatures` `sha2_hwcap::STORAGE` (`HWCAP_SHA2`)
and tail-jumping to `sha2::sha256::aarch64_sha2::compress`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  ptsTo ptsToU8 emp Entails sepExists_intro pure_sepConj_intro_right
  rwDataAtomInit_realizes_bytes realizeRODataBytes
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RWDataAtomInit)
open CryptoGames.HMAC (ShaState chunks64)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom
  rNvNtCsdxtPBhYKizk_4sha26consts3K32Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom
  sha2_cst16_off0Atom sha2_cst16_off10Atom sha2_cst16_off20Atom sha2_cst16_off30Atom
  sha2_cst16_off40Atom sha2_cst16_off50Atom sha2_cst16_off60Atom sha2_cst16_off70Atom
  sha2_cst16_off80Atom sha2_cst16_off90Atom sha2_cst16_offa0Atom sha2_cst16_offb0Atom
  sha2_cst16_offc0Atom sha2_cst16_offd0Atom sha2_cst16_offe0Atom sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw (
  Sha2Cst16Loaded aarch64Sha2CompressSpec aarch64_sha2_compress_atom_ok
)

/-! ## 1. Exported Symbol, `sha2_hwcap::STORAGE` Invariant, Placement, & Context -/

/-- Mangled Rust symbol name for `sha2::sha256::compress256`. -/
@[expose] def compress256Sym : String :=
  "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256"

/-- Reusable hardware-SHA256 `sha2_hwcap::STORAGE` invariant (`0xff#8` uninitialized or `1#8` enabled)
bundled with persistent `AtomSep.cpuSha256`. -/
@[expose] def Sha256HwStorageInv (pl : LinkPlacement) : SepProp :=
  (∃ₛ b : BitVec 8,
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗ AtomSep.cpuSha256

theorem Sha256HwStorageInv_of_ff (pl : LinkPlacement) :
    (ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 0xff#8 ∗
      AtomSep.cpuSha256) ⊢ Sha256HwStorageInv pl := by
  unfold Sha256HwStorageInv
  refine AtomSep.sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ 0xff#8))
  exact pure_sepConj_intro_right (Or.inl rfl) Entails.rfl

theorem Sha256HwStorageInv_of_one (pl : LinkPlacement) :
    (ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 1#8 ∗
      AtomSep.cpuSha256) ⊢ Sha256HwStorageInv pl := by
  unfold Sha256HwStorageInv
  refine AtomSep.sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ 1#8))
  exact pure_sepConj_intro_right (Or.inr rfl) Entails.rfl

/-- Initial `RWDataAtomInit` ownership of `sha2_hwcap::STORAGE` (`[0xff#8]`) together with
`AtomSep.cpuSha256` establishes `Sha256HwStorageInv pl`. -/
theorem Sha256HwStorageInv_init (pl : LinkPlacement) :
    (RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom pl ∗
      AtomSep.cpuSha256) ⊢ Sha256HwStorageInv pl :=
  Entails.trans (AtomSep.sepConj_mono_left _ (rwDataAtomInit_realizes_bytes _ pl)) (Sha256HwStorageInv_of_ff pl)

/-- Static symbol-to-atom and veneer-absence placement conditions for `sha2::sha256::compress256`. -/
structure Compress256Placement (pl : LinkPlacement) : Prop where
  sym_compress256 :
    pl.symAddr compress256Sym =
      pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id := by decide
  ven_hwcap :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id 0x1df8 = none := by decide
  ven_tail :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id 0x1e34 = none := by decide

@[expose] def Compress256Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom pl ∗
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
  RODataAtomLoaded rNvNtCsdxtPBhYKizk_4sha26consts3K32Atom pl ∗
  RODataAtomLoaded sha2_cst16_off0Atom pl ∗ RODataAtomLoaded sha2_cst16_off10Atom pl ∗
  RODataAtomLoaded sha2_cst16_off20Atom pl ∗ RODataAtomLoaded sha2_cst16_off30Atom pl ∗
  RODataAtomLoaded sha2_cst16_off40Atom pl ∗ RODataAtomLoaded sha2_cst16_off50Atom pl ∗
  RODataAtomLoaded sha2_cst16_off60Atom pl ∗ RODataAtomLoaded sha2_cst16_off70Atom pl ∗
  RODataAtomLoaded sha2_cst16_off80Atom pl ∗ RODataAtomLoaded sha2_cst16_off90Atom pl ∗
  RODataAtomLoaded sha2_cst16_offa0Atom pl ∗ RODataAtomLoaded sha2_cst16_offb0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offc0Atom pl ∗ RODataAtomLoaded sha2_cst16_offd0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offe0Atom pl ∗ RODataAtomLoaded sha2_cst16_offf0Atom pl

instance instSepPersistentCompress256Ctx (pl : LinkPlacement) :
    SepPersistent (Compress256Ctx pl) := by
  unfold Compress256Ctx; infer_instance

/-! ## 2. State Layout & `AbiSpec` Contracts (`compress256HwSpec`, `compress256Spec`) -/

/-- 32-byte little-endian byte encoding of the 8 `u32` chaining words in `ShaState`. -/
@[expose] def sha256StateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap Arm64.leBytes32

/-- Spatial ownership of a 32-byte SHA-256 chaining state at `ptr`. -/
@[expose] def sha256StateAt (ptr : BitVec 64) (dq : Dfrac) (st : ShaState) : SepProp :=
  ptsTo ptr dq (sha256StateBytes st)

/-- Parameterized hardware `AbiSpec` for `sha2::sha256::compress256` threading `hwcapInv`. -/
@[expose] def compress256HwSpec (pl : LinkPlacement) (hwcapSN : Nat) (hwcapInv : SepProp)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max 32 hwcapSN
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (Sha256HwStorageInv pl ∗ hwcapInv ∗
      sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha256HwStorageInv pl ∗ hwcapInv ∗
    sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- Standard hardware `AbiSpec` for `sha2::sha256::compress256` (`208` B stack, `emp` `hwcap` invariant). -/
@[expose] def compress256Spec (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (Sha256HwStorageInv pl ∗
      sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha256HwStorageInv pl ∗
    sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-! ## 3. ProofLib V5 Tier-0 `MidProg` Proof & Top-Level `AbiCallOk` Contracts -/

open ProofLib.V4 (Val SymId wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch arm64CalleeHasJump26 frameChunksTopNonAllocaBytes FrameChunksAbLayout)
open ProofLib.Core.V5 (wpProgCall progArch midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr
  aapcs64GprVals matchGprList
)
open GeneratedLean.VDec.Sha2V5Compress256Decomp (
  sha2Compress256_cc sha2Compress256_ccTable sha2Compress256_hints sha2Compress256_l2
  sha2Compress256_lowerSoundWith
)

private theorem compress256_call_relocs :
    ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x1df8 ∨ r.offset = 0x1e34 := by
  decide +kernel

private theorem hwcap_bit6_to_byte {v0 : BitVec 64} (h : (v0 &&& 0x40#64) ≠ 0#64) :
    BitVec.truncate 8 (BitVec.truncate 32 v0 >>> 6 &&& 1#32) = 1#8 := by
  bv_solve

private theorem sha256HwStorageInv_dup_cpu (pl : LinkPlacement) :
    Sha256HwStorageInv pl ⊢ AtomSep.cpuSha256 ∗ Sha256HwStorageInv pl := by
  conv => lhs; unfold Sha256HwStorageInv; rw [AtomSep.pers_dup AtomSep.cpuSha256]
  unfold Sha256HwStorageInv
  sep_perm

private theorem abiCallOk_extract_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx C : SepProp} {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (hC : ∀ rb, spec.pre rb ⊢ C ∗ spec.pre rb)
    (hok : AbiCallOk onExit entry (ctx ∗ C) spec flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  exact AtomSep.Reaches.mono_pre
    (Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hC rb))))
      (by sep_perm))
    (hok rb cap hsp hcap)

/-- Atom-addressed hardware `AbiCallOk` contract for `sha2::sha256::compress256` (`0-sorry`). -/
theorem compress256_hw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hwcapVal : BitVec 64} {hwcapSN : Nat} {hwcapInv : SepProp}
    (hpl : Compress256Placement pl) (hctx : ctx ⊢ Compress256Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x40#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id) ctx
      (compress256HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  refine abiCallOk_extract_ctx (C := AtomSep.cpuSha256)
    (spec := compress256HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
    (fun rb => by
      dsimp only [compress256HwSpec]
      exact Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (sha256HwStorageInv_dup_cpu pl)))
        (by sep_perm)) ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuSha256
  have hctx' : ctx' ⊢ Compress256Ctx pl :=
    Entails.trans (AtomSep.sepConj_elim_left ctx AtomSep.cpuSha256) hctx
  have hcpu' : ctx' ⊢ AtomSep.cpuSha256 := AtomSep.sepConj_elim_right ctx AtomSep.cpuSha256
  have hhwcap' : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx'
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left ctx AtomSep.cpuSha256) hhwcap
  let entryAddr := pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id
  let storageAddr := pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id
  let k32Addr := pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26consts3K32Atom.id
  let entryStack := 176 + Nat.max 32 hwcapSN
  let extraSymAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then storageAddr
    else if s == 1 then k32Addr
    else 0#64
  let callees : List (Arm64ExtCallee onExit ctx' sha2Compress256_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 2 1 0 1 (pl.symAddr getauxvalHwcapSym)
        (fun _ => hwcapInv)
        (fun _ rs => ⌜rs = [hwcapVal]⌝ ∗ hwcapInv)
        (fun _ => Entails.rfl)
        (fun _ rb' => by
          dsimp only [hwcapCalleeSpec, aapcs64GprVals]
          exact AtomSep.pure_sepConj_elim_left fun h =>
            AtomSep.pure_sepConj_intro_left (by simp [h]) Entails.rfl)
        hhwcap',
      Arm64ExtCallee.ofAbiCallOk 3 2 3 0
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id)
        (fun xs =>
          ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 64 * nBlocks⌝ ∗
          (sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes))
        (fun _ _ =>
          sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
          ptsTo blocksPtr dqBlk blocksBytes)
        (fun rb => by
          dsimp only [aarch64Sha2CompressSpec, aapcs64GprVals,
            sha256StateAt, sha256StateBytes,
            LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs.shaStateBytes]
          exact AtomSep.pure_sepConj_elim_left fun ⟨hxs, hlen⟩ => by
            injection hxs with hx0 hrest
            injection hrest with hx1 hrest2
            injection hrest2 with hx2 _
            exact AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hx2, hlen⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [aarch64Sha2CompressSpec, sha256StateAt, sha256StateBytes,
            LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs.shaStateBytes]
          exact Entails.rfl)
        (aarch64_sha2_compress_atom_ok
          (Entails.trans hctx' (by dsimp only [Compress256Ctx]; sep_perm))
          (Entails.trans hctx' (by dsimp only [Compress256Ctx, Sha2Cst16Loaded]; sep_perm))
          hcpu'
          statePtr blocksPtr dqBlk initState blocksBytes nBlocks) ]
  have hCode : ctx' ⊢ CodeAtomLoaded rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom pl :=
    Entails.trans hctx' (by dsimp only [Compress256Ctx]; sep_perm)
  have hVen : ctx' ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom pl :=
    Entails.trans (by sep_perm)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
        rcases compress256_call_relocs r hr hk with hoff | hoff <;> rw [hoff]
        · exact hpl.ven_hwcap
        · exact hpl.ven_tail)
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 4) (entryCcId := 0) (entryAddr := entryAddr) (entryStack := entryStack)
    (cc := sha2Compress256_cc)
    (fn := sha2Compress256_l2) (callees := callees) (extraSymAddr := extraSymAddr)
    (by decide)
    (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (fun envCtx hSym _ _ hEnvCalls => by
      refine sha2Compress256_lowerSoundWith onExit pl ctx' envCtx (Nat.max 32 hwcapSN)
        (fun d => Arm64ExtCallee.stackOf 4 entryStack callees d.sym) hCode hVen ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [sha2Compress256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            hwcapCalleeSpec, aarch64Sha2CompressSpec]
      · exact Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [sha2Compress256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact ⟨rfl, rfl, by
              simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, getauxvalHwcapSym]⟩
          · exact ⟨rfl, rfl, by
              simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl⟩)
      · intro d hd
        simp only [sha2Compress256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]
        simp [callees, extraSymAddr, k32Addr, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl
      · intro d hd
        simp only [sha2Compress256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]
        simp [callees, extraSymAddr, storageAddr, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl
      · intro d hd hj _
        simp only [sha2Compress256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · have : arm64CalleeHasJump26 rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom
            { sym := 2, target := .sym "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap" false,
              addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } = false := by decide +kernel
          rw [this] at hj; cases hj
        · simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            aarch64Sha2CompressSpec, frameChunksTopNonAllocaBytes, sha2Compress256_hints]
          decide)
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 3) (nRets := 0)
    (abiSpec := compress256HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, entryStack, compress256HwSpec])
    (fun xs =>
      ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 64 * nBlocks⌝ ∗
      (Sha256HwStorageInv pl ∗ hwcapInv ∗
        sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes))
    (fun _ _ =>
      Sha256HwStorageInv pl ∗ hwcapInv ∗
      sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
      ptsTo blocksPtr dqBlk blocksBytes)
    (fun rb => by
      dsimp only [compress256HwSpec, aapcs64GprVals]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hlen⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨by simp [hx0, hx1, hx2], hlen⟩ Entails.rfl)
    (fun _ _ => by dsimp only [compress256HwSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2] =>
        refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hxs, hblk_len⟩ => ?_
        injection hxs with ha0 hrest
        injection hrest with ha1 hrest2
        injection hrest2 with ha2 _
        subst a0; subst a1; subst a2
        conv => lhs; dsimp only [Sha256HwStorageInv]
        rw [AtomSep.sepConj_assoc]
        rw [AtomSep.sepExists_sepConj_left]
        refine AtomSep.sepExists_elim fun b => ?_
        rw [AtomSep.sepConj_assoc]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜b = 0xff#8 ∨ b = 1#8⌝ ∗
          (ptsToU8 storageAddr .full b ∗ AtomSep.cpuSha256 ∗ hwcapInv ∗
            sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)) ?_
        refine AtomSep.pure_sepConj_elim_left fun hb : b = 0xff#8 ∨ b = 1#8 => ?_
        prog_inline
        intro ab _
        prog_alloca_split (ab 0) into [8, 72]
        have htail {P : SepProp}
            (hP : P ⊢
              (ptsToU8 storageAddr .full 1#8 ∗ AtomSep.cpuSha256) ∗ hwcapInv ∗
              sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes ∗
              AtomSep.ptsToU64 (ab 0) .full statePtr ∗ AtomSep.ptsToUninit (ab 0 + 8#64) 72 ∗
              ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝) :
            P ⊢ wpBlockTerm
              (progArch arm64V4Arch .erased
                (Arm64ExtCallee.progOf 4 0 sha2Compress256_l2
                  (FrameChunksAbLayout sha2Compress256_hints.frameSize sha2Compress256_hints.chunks))
                (Arm64ExtCallee.envCtxOf 4 entryAddr callees extraSymAddr)
                { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased
              (Arm64ExtCallee.envCtxOf 4 entryAddr callees extraSymAddr)
              { tlsBase := 0#64 } sha2Compress256_l2 ab
              (fun rets => |==> (midAllocaRes arm64V4Arch.logic sha2Compress256_l2.allocas ab ∗
                matchGprList 0 rets (fun _ =>
                  Sha256HwStorageInv pl ∗ hwcapInv ∗
                  sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
                  ptsTo blocksPtr dqBlk blocksBytes)))
              (fun rets => |==> (midAllocaRes arm64V4Arch.logic sha2Compress256_l2.allocas ab ∗
                matchGprList 0 rets (fun _ =>
                  Sha256HwStorageInv pl ∗ hwcapInv ∗
                  sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
                  ptsTo blocksPtr dqBlk blocksBytes)))
              (fun o _ => onExit o) 37 [.int .w64 blocksPtr, .int .w64 (BitVec.ofNat 64 nBlocks)] := by
          refine Entails.trans hP ?_
          prog_steps_block
          prog_ext_call! => _
          dsimp only [matchGprList]
          sep_rw [Sha256HwStorageInv_of_one pl]
          prog_reclaim
          sep_perm
        rcases hb with rfl | rfl
        · prog_steps_block
          prog_steps_block
          prog_steps_block
          prog_ext_call! => r0
          rw [AtomSep.sepConj_assoc]
          refine AtomSep.pure_sepConj_elim_left fun hr0 => ?_
          injection hr0 with hr0; subst hr0
          prog_steps_block
          rw [hwcap_bit6_to_byte hhw_bit, beq_eq_false_iff_ne.mpr hhw_bit]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact htail (by dsimp only [ptsToU8, AtomSep.ptsToU64]; sep_perm)
        · prog_steps_block
          exact htail (by dsimp only [ptsToU8, AtomSep.ptsToU64]; sep_perm))
  simpa [Arm64ExtCallee.envCtxOf_symAddr, callees, Arm64ExtCallee.symAddrOf,
    Arm64ExtCallee.ofAbiCallOk, entryAddr] using hRes

/-- Symbol-addressed hardware `AbiCallOk` contract for `_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256` (`0-sorry`). -/
theorem compress256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : Compress256Placement pl) (hctx : ctx ⊢ Compress256Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x40#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr compress256Sym) ctx
      (compress256Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  rw [hpl.sym_compress256,
    (by unfold compress256Spec compress256HwSpec; congr 1
        · funext rb; sep_perm
        · funext rb rb'; sep_perm :
      compress256Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks =
        compress256HwSpec pl 32 emp statePtr blocksPtr dqBlk initState blocksBytes nBlocks)]
  exact compress256_hw_atom_ok hpl hctx hhw_bit hhwcap statePtr blocksPtr dqBlk
    initState blocksBytes nBlocks

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256
