/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw
import ProofLib.Arm64.ABI.RodataReloc
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import GeneratedLean.VDec.Sha2V5Compress512Decomp

/-!
# `AbiCallOk` Hardware SHA-512 Contracts (`Crypto.Sha2.Compress512`)

Proves layout-independent `AbiCallOk` contracts (`compress512_hw_atom_ok` and `compress512_sym_ok`)
for `_RNvNtCsdxtPBhYKizk_4sha26sha51211compress512` dispatching via `sha3_hwcap` (`cpufeatures`)
to `_RNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compress` in `GeneratedLean.CryptoAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  ptsTo ptsToU8 emp Entails sepExists_intro pure_sepConj_intro_right
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded RWDataAtomInit
  rwDataAtomInit_realizes_bytes
)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoVerification.E2E (Sha512State chunks128 sha512StateBytesLE)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
  sha2_cst16_off100Atom sha2_cst16_off110Atom sha2_cst16_off120Atom sha2_cst16_off130Atom
  sha2_cst16_off140Atom sha2_cst16_off150Atom sha2_cst16_off160Atom sha2_cst16_off170Atom
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase (Sha512Cst16Ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw (
  Aarch64Sha3Ctx aarch64Sha3CompressSpec aarch64_sha3_compress_atom_ok
)

/-! ## 1. Exported Symbol, `sha3_hwcap::STORAGE` Invariant, Placement, & Persistent Context -/

/-- Mangled Rust symbol name for `sha2::sha512::compress512`. -/
@[expose] def compress512Sym : String :=
  "_RNvNtCsdxtPBhYKizk_4sha26sha51211compress512"

/-- Writable `sha2::sha512::sha3_hwcap::STORAGE` byte invariant (`0xff#8` uninitialized or `1#8` HW-enabled)
bundled with persistent `AtomSep.cpuSha512`. -/
@[expose] def Sha512HwStorageInv (pl : LinkPlacement) : SepProp :=
  (∃ₛ b : BitVec 8,
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗ AtomSep.cpuSha512

theorem Sha512HwStorageInv_of_ff (pl : LinkPlacement) :
    (ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 0xff#8 ∗
      AtomSep.cpuSha512) ⊢ Sha512HwStorageInv pl := by
  unfold Sha512HwStorageInv
  refine AtomSep.sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ 0xff#8))
  exact pure_sepConj_intro_right (Or.inl rfl) Entails.rfl

theorem Sha512HwStorageInv_of_one (pl : LinkPlacement) :
    (ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 1#8 ∗
      AtomSep.cpuSha512) ⊢ Sha512HwStorageInv pl := by
  unfold Sha512HwStorageInv
  refine AtomSep.sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ 1#8))
  exact pure_sepConj_intro_right (Or.inr rfl) Entails.rfl

theorem Sha512HwStorageInv_init (pl : LinkPlacement) :
    (RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom pl ∗
      AtomSep.cpuSha512) ⊢ Sha512HwStorageInv pl :=
  Entails.trans (AtomSep.sepConj_mono_left _ (rwDataAtomInit_realizes_bytes _ pl)) (Sha512HwStorageInv_of_ff pl)

/-- Link-placement hypotheses required by `sha2::sha512::compress512`. -/
structure Compress512Placement (pl : LinkPlacement) : Prop where
  sym_compress512 :
    pl.symAddr compress512Sym =
      pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id := by decide
  ven_hwcap :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id 0x25e4 = none := by decide
  ven_tail :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id 0x2624 = none := by decide

@[expose] def Compress512Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom pl ∗
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
  RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ∗
  RODataAtomLoaded sha2_cst16_off100Atom pl ∗ RODataAtomLoaded sha2_cst16_off110Atom pl ∗
  RODataAtomLoaded sha2_cst16_off120Atom pl ∗ RODataAtomLoaded sha2_cst16_off130Atom pl ∗
  RODataAtomLoaded sha2_cst16_off140Atom pl ∗ RODataAtomLoaded sha2_cst16_off150Atom pl ∗
  RODataAtomLoaded sha2_cst16_off160Atom pl ∗ RODataAtomLoaded sha2_cst16_off170Atom pl

instance instSepPersistentCompress512Ctx (pl : LinkPlacement) :
    SepPersistent (Compress512Ctx pl) := by
  unfold Compress512Ctx; infer_instance

/-! ## 2. State Layout & `AbiSpec` Definitions (`compress512HwSpec`, `compress512Spec`) -/

/-- 64-byte little-endian byte encoding of the 8 `u64` chaining words in `Sha512State`. -/
@[expose] def sha512StateBytes (st : Sha512State) : List (BitVec 8) :=
  st.toList.flatMap Arm64.leBytes64

/-- Bridge showing `sha512StateBytes` is definitionally identical to `E2E.sha512StateBytesLE`. -/
theorem sha512StateBytes_eq_sha512StateBytesLE (st : Sha512State) :
    sha512StateBytes st = sha512StateBytesLE st := rfl

/-- Spatial ownership of a 64-byte SHA-512 chaining state at `ptr`. -/
@[expose] def sha512StateAt (ptr : BitVec 64) (dq : Dfrac) (st : Sha512State) : SepProp :=
  ptsTo ptr dq (sha512StateBytes st)

/-- Parameterized hardware `AbiSpec` for `sha2::sha512::compress512` threading `hwcapInv`. -/
@[expose] def compress512HwSpec (pl : LinkPlacement) (hwcapSN : Nat) (hwcapInv : SepProp)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 256 + Nat.max 48 hwcapSN
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (Sha512HwStorageInv pl ∗ hwcapInv ∗
      sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha512HwStorageInv pl ∗ hwcapInv ∗
    sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- `emp`-instantiated (`304` B stack) `AbiSpec` for `sha2::sha512::compress512`. -/
@[expose] def compress512Spec (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 304
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (Sha512HwStorageInv pl ∗
      sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha512HwStorageInv pl ∗
    sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

@[simp] theorem compress512Spec_frameX16 (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem compress512Spec_frameX30 (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. ProofLib V5 (`MidProg`) Proof & Top-Level `AbiCallOk` Contracts -/

open AtomSep.ABI.V2 (atomVeneersLoaded_of_relocs)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.Sha2V5Compress512Decomp (
  sha2Compress512_cc sha2Compress512_ccTable sha2Compress512_hints
  sha2Compress512_l2 sha2Compress512_lowerSoundWith
)

private theorem compress512_call_reloc_offsets :
    ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x25e4 ∨ r.offset = 0x2624 := by
  decide +kernel

private theorem compress512_hwcap_no_jump26 :
    ProofLib.Arm64.V4.arm64CalleeHasJump26 rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom
      { sym := 2
        target := .sym "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap" false
        addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } = false := by
  decide +kernel

private theorem compress512_top_non_alloca_ge_48 :
    48 ≤ ProofLib.Arm64.V4.frameChunksTopNonAllocaBytes sha2Compress512_hints.chunks := by
  decide +kernel

private theorem sha512HwStorageInv_dup_cpu (pl : LinkPlacement) :
    Sha512HwStorageInv pl ⊢ AtomSep.cpuSha512 ∗ Sha512HwStorageInv pl := by
  conv => lhs; unfold Sha512HwStorageInv; rw [AtomSep.pers_dup AtomSep.cpuSha512]
  unfold Sha512HwStorageInv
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

/-- Hardware-dispatched `AbiCallOk` for `rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom`. -/
theorem compress512_hw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hwcapVal : BitVec 64} {hwcapSN : Nat} {hwcapInv : SepProp}
    (hpl : Compress512Placement pl) (hctx : ctx ⊢ Compress512Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id) ctx
      (compress512HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  refine abiCallOk_extract_ctx (C := AtomSep.cpuSha512)
    (spec := compress512HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
    (fun rb => by
      dsimp only [compress512HwSpec]
      exact Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (sha512HwStorageInv_dup_cpu pl)))
        (by sep_perm)) ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuSha512
  have hctx' : ctx' ⊢ Compress512Ctx pl :=
    Entails.trans (AtomSep.sepConj_elim_left ctx AtomSep.cpuSha512) hctx
  have hhwcap' : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx'
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv) :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_left ctx AtomSep.cpuSha512) hhwcap
  let storageAddr := pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id
  let sha3Addr := pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id
  let roAddr := pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id
  let entryAddr := pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id
  let extraSymAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then storageAddr else if s == 1 then roAddr else 0#64
  let calleeHwcap : Arm64ExtCallee onExit ctx' sha2Compress512_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 2 1 0 1 (pl.symAddr getauxvalHwcapSym)
      (fun _ => hwcapInv)
      (fun _ rs => ⌜rs = [hwcapVal]⌝ ∗ hwcapInv)
      (fun rb => by dsimp only [hwcapCalleeSpec]; sep_perm)
      (fun rb rb' => by
        dsimp only [hwcapCalleeSpec, aapcs64GprVals]
        apply AtomSep.pure_sepConj_elim_left; intro hx0; subst hx0
        exact AtomSep.pure_sepConj_intro_left rfl Entails.rfl)
      hhwcap'
      (by decide +kernel)
  let calleeSha3 : Arm64ExtCallee onExit ctx' sha2Compress512_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 3 2 3 0 sha3Addr
      (fun xs =>
        ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 128 * nBlocks⌝ ∗
        (sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes))
      (fun _ _ =>
        sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
        ptsTo blocksPtr dqBlk blocksBytes)
      (fun rb => by
        dsimp only [aarch64Sha3CompressSpec, aapcs64GprVals, sha512StateAt]
        rw [sha512StateBytes_eq_sha512StateBytesLE]
        apply AtomSep.pure_sepConj_elim_left; rintro ⟨hxs, hlen⟩
        injection hxs with hx0 htl1; injection htl1 with hx1 htl2; injection htl2 with hx2 _
        exact AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hx2, hlen⟩ (by sep_perm))
      (fun rb rb' => by
        dsimp only [aarch64Sha3CompressSpec, sha512StateAt]
        rw [sha512StateBytes_eq_sha512StateBytesLE]; sep_perm)
      (aarch64_sha3_compress_atom_ok
        (Entails.trans (AtomSep.sepConj_mono hctx Entails.rfl)
          (by dsimp only [Compress512Ctx, Aarch64Sha3Ctx, Sha512Cst16Ctx]; sep_perm))
        statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
      (by decide +kernel)
  let callees : List (Arm64ExtCallee onExit ctx' sha2Compress512_ccTable .sysv) :=
    [calleeHwcap, calleeSha3]
  let entryStack : Nat := 256 + Nat.max 48 hwcapSN
  let abPred : (AllocaId → BitVec 64) → Prop :=
    ProofLib.Arm64.V4.FrameChunksAbLayout sha2Compress512_hints.frameSize sha2Compress512_hints.chunks
  have hVen : ctx' ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom pl :=
    Entails.trans (by sep_frame) <|
      atomVeneersLoaded_of_relocs fun r hr hk => by
        rcases compress512_call_reloc_offsets r hr hk with hoff | hoff
        · rw [hoff]; exact hpl.ven_hwcap
        · rw [hoff]; exact hpl.ven_tail
  have hLinked : Arm64ProgLinked onExit ctx'
      (Arm64ExtCallee.progOf 4 0 sha2Compress512_l2 abPred)
      (Arm64ExtCallee.envCtxOf 4 entryAddr callees extraSymAddr)
      (Arm64ExtCallee.stackOf 4 entryStack callees) .sysv :=
    arm64ProgLinked_midFn_ext (entrySym := 4) (entryCcId := 0) (entryAddr := entryAddr)
      (entryStack := entryStack) (cc := sha2Compress512_cc) (fn := sha2Compress512_l2)
      (abPred := abPred) (callees := callees) (extraSymAddr := extraSymAddr)
      (by decide +kernel)
      (by dsimp only [callees, calleeHwcap, calleeSha3, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
      (by dsimp only [callees, calleeHwcap, calleeSha3, List.map, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
      (fun envCtx hSym hInd hConv hEnvCalls =>
        sha2Compress512_lowerSoundWith onExit pl ctx' envCtx (Nat.max 48 hwcapSN)
          (fun d => Arm64ExtCallee.stackOf 4 entryStack callees d.sym)
          (Entails.trans hctx' (by dsimp only [Compress512Ctx]; sep_perm))
          hVen
          (fun d hd => by
            simp only [sha2Compress512_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · dsimp only [callees, calleeHwcap, calleeSha3, Arm64ExtCallee.stackOf,
                Arm64ExtCallee.ofAbiCallOk, hwcapCalleeSpec]
              exact Nat.le_max_right 48 hwcapSN
            · dsimp only [callees, calleeHwcap, calleeSha3, Arm64ExtCallee.stackOf,
                Arm64ExtCallee.ofAbiCallOk, aarch64Sha3CompressSpec]
              exact Nat.le_max_left 48 hwcapSN)
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
            simp only [sha2Compress512_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact ⟨rfl, rfl, by
                simp only [LinkPlacement.resolveTarget_sym_zero, callees, calleeHwcap,
                  Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, beq_self_eq_true,
                  ↓reduceIte, getauxvalHwcapSym]⟩
            · exact ⟨rfl, rfl, by
                simp only [LinkPlacement.resolveTarget_atom_zero, callees, calleeHwcap, calleeSha3,
                  Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, beq_iff_eq,
                  show (3 : SymId) ≠ 2 by decide +kernel, ↓reduceIte, sha3Addr]; rfl⟩)
          (fun d hd => by
            simp only [sha2Compress512_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd
            rw [hSym]
            simp only [LinkPlacement.resolveTarget_atom_zero, callees, calleeHwcap, calleeSha3,
              Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, extraSymAddr,
              roAddr]
            rfl)
          (fun d hd => by
            simp only [sha2Compress512_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd
            rw [hSym]
            simp only [LinkPlacement.resolveTarget_atom_zero, callees, calleeHwcap, calleeSha3,
              Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, extraSymAddr,
              storageAddr]
            exact BitVec.add_zero _)
          (fun d hd hJump _ => by
            simp only [sha2Compress512_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · rw [compress512_hwcap_no_jump26] at hJump; cases hJump
            · dsimp only [callees, calleeHwcap, calleeSha3, Arm64ExtCallee.stackOf,
                Arm64ExtCallee.ofAbiCallOk, aarch64Sha3CompressSpec]
              exact compress512_top_non_alloca_ge_48))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 3) (nRets := 0)
    (tp := 0#64) (abiSpec := compress512HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by
      dsimp only [callees, calleeHwcap, calleeSha3, Arm64ExtCallee.stackOf,
        Arm64ExtCallee.ofAbiCallOk, List.foldr, compress512HwSpec, entryStack]
      exact Nat.le_refl _)
    (fun xs =>
      ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 128 * nBlocks⌝ ∗
      (Sha512HwStorageInv pl ∗ hwcapInv ∗
        sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes))
    (fun _ _ =>
      Sha512HwStorageInv pl ∗ hwcapInv ∗
      sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
      ptsTo blocksPtr dqBlk blocksBytes)
    (fun rb => by
      dsimp only [compress512HwSpec, aapcs64GprVals]
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hlen⟩
      exact AtomSep.pure_sepConj_intro_left ⟨by simp [hx0, hx1, hx2], hlen⟩ Entails.rfl)
    (fun _ _ => by dsimp only [compress512HwSpec]; exact Entails.rfl)
    (fun xs _ => by
      prog_inline
      intro ab _
      dsimp only [Sha512HwStorageInv]
      refine Entails.trans (Q :=
          ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 128 * nBlocks⌝ ∗
          (∃ₛ b : BitVec 8, ptsToU8 storageAddr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗
          AtomSep.cpuSha512 ∗
          hwcapInv ∗ sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes ∗
          midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sha2Compress512_l2.allocas ab)
        (by sep_frame) ?_
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hblk_len⟩
      rw [AtomSep.sepExists_sepConj_left]
      apply AtomSep.sepExists_elim; intro b
      refine Entails.trans (Q := ⌜b = 0xff#8 ∨ b = 1#8⌝ ∗
          ptsToU8 storageAddr .full b ∗ AtomSep.cpuSha512 ∗ hwcapInv ∗ sha512StateAt statePtr .full initState ∗
          ptsTo blocksPtr dqBlk blocksBytes ∗
          midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sha2Compress512_l2.allocas ab)
        (by sep_perm) ?_
      apply AtomSep.pure_sepConj_elim_left; intro hb
      prog_alloca_split (ab 0) into [8, 152]
      prog_enter
      prog_steps_block
      let blkPost : List Val → SepProp := fun rets =>
        |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sha2Compress512_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            ((∃ₛ b : BitVec 8, ptsToU8 storageAddr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗
              AtomSep.cpuSha512) ∗
            hwcapInv ∗
            sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
            ptsTo blocksPtr dqBlk blocksBytes)
      have htail :
          ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 statePtr)) ∗
          ptsToU8 storageAddr .full 1#8 ∗ AtomSep.cpuSha512 ∗ hwcapInv ∗
          sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes ∗
          ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ AtomSep.ptsToUninit (ab 0 + 8#64) 152 ∗ emp ⊢
          wpBlockTerm
            (progArch ProofLib.Arm64.V4.arm64V4Arch .erased (Arm64ExtCallee.progOf 4 0 sha2Compress512_l2 abPred)
              (Arm64ExtCallee.envCtxOf 4 entryAddr callees extraSymAddr) { tlsBase := 0#64 }
              (fun o _ => onExit o))
            .erased (Arm64ExtCallee.envCtxOf 4 entryAddr callees extraSymAddr) { tlsBase := 0#64 }
            sha2Compress512_l2 ab blkPost blkPost (fun o _ => onExit o)
            45 [.int .w64 blocksPtr, .int .w64 (BitVec.ofNat 64 nBlocks)] := by
        prog_enter
        prog_steps_block
        prog_ext_call! => _
        dsimp only [blkPost, matchGprList]
        prog_reclaim
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU8 storageAddr .full 1#8 ∗ AtomSep.cpuSha512) ∗
          hwcapInv ∗
          sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
          ptsTo blocksPtr dqBlk blocksBytes) ?_
        exact Entails.trans (AtomSep.sepConj_mono_left _ (Sha512HwStorageInv_of_one pl))
          (by unfold Sha512HwStorageInv; sep_perm)
      rcases hb with rfl | rfl
      · simp only [show (BitVec.zeroExtend 32 (255#8) == 1#32) = false by decide +kernel,
          Bool.false_eq_true, ↓reduceIte]
        prog_enter
        prog_steps_block
        simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 255#8) == 255#32) = true by decide +kernel,
          ↓reduceIte]
        prog_enter
        prog_steps_block
        prog_ext_call! => r0
        rw [AtomSep.sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro hr0; cases hr0
        prog_steps_block
        have hbit : (hwcapVal &&& 2228224#64 == 0#64) = false := beq_eq_false_iff_ne.mpr hhw_bit
        simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm) htail
      · simp only [show (BitVec.zeroExtend 32 (1#8) == 1#32) = true by decide +kernel, ↓reduceIte]
        exact htail)
    (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, callees, calleeHwcap, calleeSha3,
    Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, List.foldr, entryAddr] using hRes

/-- Symbol-addressed `AbiCallOk` contract (`304` B stack, `emp` hwcap invariant) for `compress512`. -/
theorem compress512_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : Compress512Placement pl) (hctx : ctx ⊢ Compress512Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr compress512Sym) ctx
      (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  rw [hpl.sym_compress512,
    (by unfold compress512Spec compress512HwSpec; congr 1
        · funext rb; sep_perm
        · funext rb rb'; sep_perm :
      compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks =
        compress512HwSpec pl 32 emp statePtr blocksPtr dqBlk initState blocksBytes nBlocks)]
  exact compress512_hw_atom_ok hpl hctx hhw_bit hhwcap
    statePtr blocksPtr dqBlk initState blocksBytes nBlocks

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512
