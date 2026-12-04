/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop
meta import ProofLib
meta import GeneratedLean.CryptoAtoms

/-!
# `AbiCallOk` Verification of `aarch64_sha3::compress` (`Compress512Hw`)

Proves `aarch64_sha3_compress_atom_ok` (`48` B stack) for
`_RNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compress` in `GeneratedLean.CryptoAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  Reaches regsOwn StackBelow ptsTo Entails
  ptsTo_append ptsTo_length_le sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoVerification.E2E (Sha512State chunks128 sha512StateBytesLE)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv (u128ToBytesLE_bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs (
  simdRev64 simdAdd2D simdExt8 sha512DoubleRound sha512KPair
  armv8Sha512InnerIter armv8Sha512Block128 packSha512State128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv (
  sha512StateBytesLE_eq_append
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv (
  armv8Sha512Block128_eq_sha512CompressState chunks128_of_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase (
  leBytes128_eq_u128ToBytesLE zipSimdLanes_add64_eq_simdAdd2D
  Sha512Cst16Ctx Sha512Cst16PtsTo sha512Cst16Ctx_ptsTo
  Sha512AllIterK roData_lanon_allIterK setSha512WorkSimd setKPairConsts
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop (
  aarch64_sha3_inner_4iters initHalf1Spec initHalf2Spec
  aarch64_sha3_init_half1 aarch64_sha3_init_half2 block128_glue
)

/-! ## 1. Context, `AbiSpec`, & Byte-Layout Helpers -/

/-- Persistent code and `.rodata` context required by `aarch64_sha3::compress`. -/
@[expose] def Aarch64Sha3Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
  RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ∗
  Sha512Cst16Ctx pl

instance instSepPersistentAarch64Sha3Ctx (pl : LinkPlacement) :
    SepPersistent (Aarch64Sha3Ctx pl) := by
  unfold Aarch64Sha3Ctx Sha512Cst16Ctx; infer_instance

/-- `AbiSpec` (`48` B stack) for `aarch64_sha3::compress(state, blocks_ptr, n_blocks)`. -/
@[expose] def aarch64Sha3CompressSpec (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (ptsTo statePtr .full (sha512StateBytesLE initState) ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    ptsTo statePtr .full
      (sha512StateBytesLE ((chunks128 blocksBytes).foldl sha512CompressState initState)) ∗
    ptsTo blocksPtr dqBlk blocksBytes

theorem aarch64Sha3CompressSpec_frameX16 (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    (aarch64Sha3CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aarch64Sha3CompressSpec_frameX30 (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    (aarch64Sha3CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem state_ptsTo_split (ptr : BitVec 64) (dq : Dfrac) (st : Sha512State) :
    let q := packSha512State128 st
    ptsTo ptr dq (sha512StateBytesLE st) =
      (ptsTo ptr dq (Arm64.leBytes128 q.1 ++ Arm64.leBytes128 q.2.1) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes128 q.2.2.1 ++ Arm64.leBytes128 q.2.2.2)) := by
  dsimp only []
  rw [sha512StateBytesLE_eq_append st, ← leBytes128_eq_u128ToBytesLE,
      ← leBytes128_eq_u128ToBytesLE, ← leBytes128_eq_u128ToBytesLE, ← leBytes128_eq_u128ToBytesLE,
      List.append_assoc (_ ++ _),
      ptsTo_append (by simp), show (Arm64.leBytes128 _ ++ Arm64.leBytes128 _).length = 32 by simp]

private theorem blk128_ptsTo_split (ptr : BitVec 64) (dq : Dfrac) {blk : List (BitVec 8)}
    (h : blk.length = 128) :
    let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
    ptsTo ptr dq blk =
      (ptsTo ptr dq (Arm64.leBytes128 (w 0) ++ Arm64.leBytes128 (w 1)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes128 (w 2) ++ Arm64.leBytes128 (w 3)) ∗
       ptsTo (ptr + 64#64) dq (Arm64.leBytes128 (w 4) ++ Arm64.leBytes128 (w 5)) ∗
       ptsTo (ptr + 96#64) dq (Arm64.leBytes128 (w 6) ++ Arm64.leBytes128 (w 7))) := by
  dsimp only []
  let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
  have hw : ∀ i < 8, Arm64.leBytes128 (w i) = (blk.drop (16 * i)).take 16 := fun i _ => by
    dsimp only [w]
    rw [leBytes128_eq_u128ToBytesLE,
        u128ToBytesLE_bytesToU128LE (List.length_take_of_le (by rw [List.length_drop]; omega))]
  have hcat : ∀ off n1 n2 : Nat, off + n1 + n2 ≤ blk.length →
      (blk.drop off).take n1 ++ (blk.drop (off + n1)).take n2 = (blk.drop off).take (n1 + n2) := by
    intro off n1 n2 _
    rw [← List.drop_drop, ← List.take_add]
  let p01 := Arm64.leBytes128 (w 0) ++ Arm64.leBytes128 (w 1)
  let p23 := Arm64.leBytes128 (w 2) ++ Arm64.leBytes128 (w 3)
  let p45 := Arm64.leBytes128 (w 4) ++ Arm64.leBytes128 (w 5)
  let p67 := Arm64.leBytes128 (w 6) ++ Arm64.leBytes128 (w 7)
  have hfull : blk = p01 ++ (p23 ++ (p45 ++ p67)) := by
    dsimp only [p01, p23, p45, p67]
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
        hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]
    dsimp only [Nat.mul_zero]
    rw [hcat 0 16 16 (by omega), hcat 32 16 16 (by omega),
        hcat 64 16 16 (by omega), hcat 96 16 16 (by omega),
        hcat 64 32 32 (by omega), hcat 32 32 64 (by omega), hcat 0 32 96 (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  have hs1 : ptsTo ptr dq (p01 ++ (p23 ++ (p45 ++ p67))) =
      (ptsTo ptr dq p01 ∗ ptsTo (ptr + 32#64) dq (p23 ++ (p45 ++ p67))) := by
    rw [ptsTo_append (by simp [p01, p23, p45, p67]), show p01.length = 32 by simp [p01]]
  have hs2 : ptsTo (ptr + 32#64) dq (p23 ++ (p45 ++ p67)) =
      (ptsTo (ptr + 32#64) dq p23 ∗ ptsTo (ptr + 64#64) dq (p45 ++ p67)) := by
    rw [ptsTo_append (by simp [p23, p45, p67]), show p23.length = 32 by simp [p23],
        Carbon.atomAddr_add_off_add]
  have hs3 : ptsTo (ptr + 64#64) dq (p45 ++ p67) =
      (ptsTo (ptr + 64#64) dq p45 ∗ ptsTo (ptr + 96#64) dq p67) := by
    rw [ptsTo_append (by simp [p45, p67]), show p45.length = 32 by simp [p45],
        Carbon.atomAddr_add_off_add]
  conv => lhs; rw [hfull]
  rw [hs1, hs2, hs3]

/-! ## 2. Single-Block (`0x64 .. 0x348`) & Multi-Block Outer Loop -/

private def GprCalleeSaved (rb rb' : MachineRegs) : Prop :=
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29

private theorem GprCalleeSaved.refl (rb : MachineRegs) : GprCalleeSaved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem GprCalleeSaved.trans {a b c : MachineRegs}
    (h1 : GprCalleeSaved a b) (h2 : GprCalleeSaved b c) : GprCalleeSaved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2⟩

private theorem aarch64_sha3_epilogue_add {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (endPtr kEndPtr : BitVec 64)
    (ab0 cd0 ef0 gh0 abF cdF efF ghF qOut0 qOut1 qOut2 qOut3 : BitVec 128)
    (sFinal : Vector (BitVec 128) 8)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = endPtr)
    (hq0 : simdAdd2D abF ab0 = qOut0)
    (hq1 : simdAdd2D cdF cd0 = qOut1)
    (hq2 : simdAdd2D efF ef0 = qOut2)
    (hq3 : simdAdd2D ghF gh0 = qOut3)
    (hcont : ∀ (rbOut : MachineRegs),
      rbOut.sp = rb.sp →
      GprCalleeSaved rb rbOut →
      rbOut.x30 = rb.x30 →
      rbOut.x0 = rb.x0 →
      rbOut.x8 = endPtr →
      rbOut.x9 = rb.x9 →
      rbOut.x1 = rb.x1 →
      rbOut.pstate = Carbon.subPState rb.x1 endPtr →
      rbOut.simd.v14 = rb.simd.v14 →
      rbOut.simd.v15 = rb.simd.v15 →
      setKPairConsts { rbOut.simd with v0 := qOut0, v1 := qOut1, v2 := qOut2, v3 := qOut3 } =
        rbOut.simd →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x344#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
         regsOwn rbOut ∗ R)
        post) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x330#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
       regsOwn { rb with
         x10 := 0#64,
         x11 := kEndPtr,
         pstate := Carbon.addPState 0xffffffffffffffff#64 1#64,
         simd := setSha512WorkSimd
           (setKPairConsts { rb.simd with v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0 })
           abF cdF efF ghF sFinal } ∗ R)
      post := by
  dsimp only [setSha512WorkSimd, setKPairConsts]
  sym_steps to 0x344
  simp only [zipSimdLanes_add64_eq_simdAdd2D, hx8, hq0, hq1, hq2, hq3]
  sym_bind_regs rbOut
  exact hcont rbOut rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
attribute [local irreducible]
  packSha512State128 sha512CompressState
  armv8Sha512InnerIter armv8Sha512Block128
  sha512DoubleRound simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
private theorem aarch64_sha3_one_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (bPtr endPtr : BitVec 64) (dqBlk : Dfrac)
    (curSt : Sha512State) {blk : List (BitVec 8)} (hblk : blk.length = 128)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx9 : rb.x9 = pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 240#64)
    (hx8 : rb.x8 = endPtr)
    (hcont : ∀ (rb' : MachineRegs),
      rb'.sp = rb.sp →
      GprCalleeSaved rb rb' →
      rb'.x30 = rb.x30 →
      rb'.x0 = rb.x0 →
      rb'.x8 = endPtr →
      rb'.x9 = pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 240#64 →
      rb'.x1 = bPtr + 128#64 →
      rb'.pstate = Carbon.subPState (bPtr + 128#64) endPtr →
      rb'.simd.v14 = rb.simd.v14 →
      rb'.simd.v15 = rb.simd.v15 →
      setKPairConsts { rb'.simd with
        v0 := (packSha512State128 (sha512CompressState curSt blk)).1,
        v1 := (packSha512State128 (sha512CompressState curSt blk)).2.1,
        v2 := (packSha512State128 (sha512CompressState curSt blk)).2.2.1,
        v3 := (packSha512State128 (sha512CompressState curSt blk)).2.2.2 } =
        rb'.simd →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x344#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
         regsOwn rb' ∗ ptsTo bPtr dqBlk blk ∗ Sha512AllIterK pl ∗ R)
        post) :
    let q0 := packSha512State128 curSt
    Reaches onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x64#64)
      (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
       regsOwn { rb with
         x1 := bPtr,
         simd := setKPairConsts { rb.simd with v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2 } } ∗
       ptsTo bPtr dqBlk blk ∗ Sha512AllIterK pl ∗ R)
      post := by
  intro q0
  rcases h1 : initHalf1Spec q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
    (bytesToU128LE ((blk.drop (16 * 0)).take 16))
    (bytesToU128LE ((blk.drop (16 * 1)).take 16))
    (bytesToU128LE ((blk.drop (16 * 2)).take 16))
    (bytesToU128LE ((blk.drop (16 * 3)).take 16))
    (bytesToU128LE ((blk.drop (16 * 4)).take 16))
    (bytesToU128LE ((blk.drop (16 * 5)).take 16))
    with ⟨⟨ab4, cd4, ef4, gh4⟩, ⟨s0, s1, s2, s3, s4, s5⟩⟩
  have hsplit := blk128_ptsTo_split bPtr dqBlk hblk; dsimp only [] at hsplit
  refine Reaches.mono_pre (by rw [hsplit]; sep_perm)
    (aarch64_sha3_init_half1 bPtr dqBlk q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
      (bytesToU128LE ((blk.drop (16 * 0)).take 16))
      (bytesToU128LE ((blk.drop (16 * 1)).take 16))
      (bytesToU128LE ((blk.drop (16 * 2)).take 16))
      (bytesToU128LE ((blk.drop (16 * 3)).take 16))
      (bytesToU128LE ((blk.drop (16 * 4)).take 16))
      (bytesToU128LE ((blk.drop (16 * 5)).take 16)) h1 rb
      (ptsTo (bPtr + 96#64) dqBlk
         (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 6)).take 16)) ++
          Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 7)).take 16))) ∗
       Sha512AllIterK pl ∗ R) post ?_)
  intro v8m v9m v27m v30m
  let rbMid : MachineRegs := { rb with x10 := 0xfffffffffffffffc#64, x11 := rb.x9 }
  have h2 := @aarch64_sha3_init_half2 onExit pl bPtr dqBlk q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
    ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5
    (bytesToU128LE ((blk.drop (16 * 6)).take 16))
    (bytesToU128LE ((blk.drop (16 * 7)).take 16))
    v8m v9m v27m v30m rbMid
    (ptsTo bPtr dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 0)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 1)).take 16))) ∗
     ptsTo (bPtr + 32#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 2)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 3)).take 16))) ∗
     ptsTo (bPtr + 64#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 4)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 5)).take 16))) ∗
     Sha512AllIterK pl ∗ R) post
  dsimp only [rbMid] at h2
  refine Reaches.mono_pre (by sep_perm) (h2 ?_)
  intro v8i v9i v10i v11i
  dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only []
  rcases hout2 : initHalf2Spec ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5
      (bytesToU128LE ((blk.drop (16 * 6)).take 16))
      (bytesToU128LE ((blk.drop (16 * 7)).take 16))
    with ⟨⟨ab8, cd8, ef8, gh8⟩, sInit⟩
  dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only []
  let rbIn : MachineRegs :=
    { rb with
      x1 := bPtr + 128#64,
      simd := setKPairConsts { rb.simd with
        v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2,
        v8 := v8i, v9 := v9i, v10 := v10i, v11 := v11i } }
  have h4 := @aarch64_sha3_inner_4iters onExit pl ab8 cd8 ef8 gh8 sInit rbIn
    (ptsTo bPtr dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 0)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 1)).take 16))) ∗
     ptsTo (bPtr + 32#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 2)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 3)).take 16))) ∗
     ptsTo (bPtr + 64#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 4)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 5)).take 16))) ∗
     ptsTo (bPtr + 96#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 6)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 7)).take 16))) ∗ R) post
  dsimp only [rbIn] at h4
  refine Reaches.mono_pre (by rw [hx9]; sep_perm) (h4 ?_)
  intro v8f v9f v10f v11f v12f v13f
  dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only []
  rcases hst1 : armv8Sha512InnerIter 0 ((ab8, cd8, ef8, gh8), sInit) with ⟨p1, s1_it⟩
  rcases hst2 : armv8Sha512InnerIter 1 (p1, s1_it) with ⟨p2, s2_it⟩
  rcases hst3 : armv8Sha512InnerIter 2 (p2, s2_it) with ⟨p3, s3_it⟩
  rcases hst4 : armv8Sha512InnerIter 3 (p3, s3_it) with ⟨⟨abF, cdF, efF, ghF⟩, sFinal⟩
  dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only []
  have hglue : (simdAdd2D abF q0.1, simdAdd2D cdF q0.2.1,
      simdAdd2D efF q0.2.2.1, simdAdd2D ghF q0.2.2.2) =
      packSha512State128 (sha512CompressState curSt blk) := by
    have hg := block128_glue q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 blk h1
    dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only [] at hg
    rw [hout2] at hg
    dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only [] at hg
    rw [hst1, hst2, hst3, hst4] at hg
    exact hg.trans (armv8Sha512Block128_eq_sha512CompressState curSt blk hblk)
  have hsetK :
      { (setKPairConsts { rb.simd with
          v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2,
          v8 := v8i, v9 := v9i, v10 := v10i, v11 := v11i }) with
        v8 := v8f, v9 := v9f, v10 := v10f, v11 := v11f, v12 := v12f, v13 := v13f } =
      setKPairConsts { rb.simd with
        v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2,
        v8 := v8f, v9 := v9f, v10 := v10f, v11 := v11f, v12 := v12f, v13 := v13f } := rfl
  rw [hsetK]
  refine aarch64_sha3_epilogue_add endPtr
    (pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 752#64)
    q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 abF cdF efF ghF
    (packSha512State128 (sha512CompressState curSt blk)).1
    (packSha512State128 (sha512CompressState curSt blk)).2.1
    (packSha512State128 (sha512CompressState curSt blk)).2.2.1
    (packSha512State128 (sha512CompressState curSt blk)).2.2.2
    sFinal
    { rb with
      x1 := bPtr + 128#64,
      simd := { rb.simd with
        v8 := v8f, v9 := v9f, v10 := v10f, v11 := v11f, v12 := v12f, v13 := v13f } }
    (Sha512AllIterK pl ∗
     ptsTo bPtr dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 0)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 1)).take 16))) ∗
     ptsTo (bPtr + 32#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 2)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 3)).take 16))) ∗
     ptsTo (bPtr + 64#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 4)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 5)).take 16))) ∗
     ptsTo (bPtr + 96#64) dqBlk
       (Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 6)).take 16)) ++
        Arm64.leBytes128 (bytesToU128LE ((blk.drop (16 * 7)).take 16))) ∗ R)
    post hx8
    (congrArg Prod.fst hglue)
    (congrArg (fun p => p.2.1) hglue)
    (congrArg (fun p => p.2.2.1) hglue)
    (congrArg (fun p => p.2.2.2) hglue) ?_
  intro rbOut hsp hcsp hx30 hx0 hx8' hx9' hx1' hpstate hv14 hv15 hsimd'
  have hk := hcont rbOut hsp hcsp hx30 hx0 hx8' (hx9'.trans hx9) hx1' hpstate hv14 hv15 hsimd'
  refine Reaches.mono_pre ?_ hk
  rw [hsplit]; sep_perm

private theorem chunks128_cons_of_len {bs : List (BitVec 8)} {k : Nat}
    (h : bs.length = 128 * (k + 1)) :
    chunks128 bs = bs.take 128 :: chunks128 (bs.drop 128) := by
  rw [chunks128_eq_map_range, chunks128_eq_map_range]
  have hd1 : bs.length / 128 = k + 1 := by omega
  have hd2 : (bs.drop 128).length / 128 = k := by rw [List.length_drop]; omega
  rw [hd1, hd2, List.range_succ_eq_map, List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  dsimp only [Function.comp_apply]
  rw [List.drop_drop, show 128 + 128 * i = 128 * (i + 1) by omega]

private theorem add128_bne_end_true (p : BitVec 64) {r : Nat} (hb : 128 * (r + 2) ≤ 2 ^ 64) :
    ((p + 128#64) != (p + BitVec.ofNat 64 (128 * (r + 2)))) = true := by
  rw [bne_iff_ne]; intro heq
  have hp := p.isLt; have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

set_option maxHeartbeats 400000 in
private theorem aarch64_sha3_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBlk : Dfrac) :
    ∀ (rem : Nat) (bPtr : BitVec 64) (curBytes : List (BitVec 8)) (curSt : Sha512State)
      (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      curBytes.length = 128 * (rem + 1) →
      128 * (rem + 1) ≤ 2 ^ 64 →
      rb.x1 = bPtr →
      rb.x8 = bPtr + BitVec.ofNat 64 (128 * (rem + 1)) →
      rb.x9 = pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 240#64 →
      (let q := packSha512State128 curSt
       setKPairConsts { rb.simd with v0 := q.1, v1 := q.2.1, v2 := q.2.2.1, v3 := q.2.2.2 } = rb.simd) →
      (∀ (rb' : MachineRegs),
        rb'.sp = rb.sp →
        GprCalleeSaved rb rb' →
        rb'.x30 = rb.x30 →
        rb'.x0 = rb.x0 →
        rb'.simd.v14 = rb.simd.v14 →
        rb'.simd.v15 = rb.simd.v15 →
        rb'.simd.v0 = (packSha512State128 ((chunks128 curBytes).foldl sha512CompressState curSt)).1 →
        rb'.simd.v1 = (packSha512State128 ((chunks128 curBytes).foldl sha512CompressState curSt)).2.1 →
        rb'.simd.v2 = (packSha512State128 ((chunks128 curBytes).foldl sha512CompressState curSt)).2.2.1 →
        rb'.simd.v3 = (packSha512State128 ((chunks128 curBytes).foldl sha512CompressState curSt)).2.2.2 →
        Reaches onExit
          (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x348#64)
          (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
           regsOwn rb' ∗ ptsTo bPtr dqBlk curBytes ∗ Sha512AllIterK pl ∗ R)
          post) →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id + 0x64#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
         regsOwn rb ∗ ptsTo bPtr dqBlk curBytes ∗ Sha512AllIterK pl ∗ R)
        post
  | 0, bPtr, curBytes, curSt, rb, R, post, hlen, _hbnd, hx1, hx8, hx9, hsimd, hpost => by
    have h128 : curBytes.length = 128 := by omega
    have hchunks : chunks128 curBytes = [curBytes] := by
      rw [chunks128_cons_of_len hlen, List.take_of_length_le (by omega),
          chunks128_of_lt _ (by rw [List.length_drop]; omega)]
    have hrb : { rb with
        x1 := bPtr,
        simd := setKPairConsts { rb.simd with
          v0 := (packSha512State128 curSt).1, v1 := (packSha512State128 curSt).2.1,
          v2 := (packSha512State128 curSt).2.2.1, v3 := (packSha512State128 curSt).2.2.2 } } = rb := by
      dsimp only at hsimd; rw [hsimd]; cases rb; dsimp only at hx1; subst hx1; rfl
    rw [congrArg regsOwn hrb.symm]
    refine aarch64_sha3_one_block bPtr (bPtr + 128#64) dqBlk curSt h128 rb R post hx9 hx8 ?_
    intro rb' hsp hcsp hx30 hx0 _hx8' _hx9' _hx1' hpstate hv14 hv15 hsimd'
    have hrb' : rb' = { rb' with pstate := Carbon.subPState (bPtr + 128#64) (bPtr + 128#64) } := by
      cases rb'; dsimp only at hpstate; subst hpstate; rfl
    rw [congrArg regsOwn hrb']; sym_branch
    have hk := hpost { rb' with pstate := Carbon.subPState (bPtr + 128#64) (bPtr + 128#64) }
    rw [hchunks, List.foldl_cons, List.foldl_nil] at hk
    have hv : ∀ sm q0 q1 q2 q3,
        setKPairConsts { sm with v0 := q0, v1 := q1, v2 := q2, v3 := q3 } = sm →
        sm.v0 = q0 ∧ sm.v1 = q1 ∧ sm.v2 = q2 ∧ sm.v3 = q3 := by
      intro sm _ _ _ _ heq; rw [← heq]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hv _ _ _ _ _ hsimd'
    exact hk hsp hcsp hx30 hx0 hv14 hv15 hv0 hv1 hv2 hv3
  | rem + 1, bPtr, curBytes, curSt, rb, R, post, hlen, hbnd, hx1, hx8, hx9, hsimd, hpost => by
    have hsplit : ptsTo bPtr dqBlk curBytes =
        (ptsTo bPtr dqBlk (curBytes.take 128) ∗ ptsTo (bPtr + 128#64) dqBlk (curBytes.drop 128)) := by
      conv => lhs; rw [← List.take_append_drop 128 curBytes]
      rw [ptsTo_append (by rw [List.length_take_of_le (by omega), List.length_drop]; omega),
          List.length_take_of_le (by omega)]
    have hrb : { rb with
        x1 := bPtr,
        simd := setKPairConsts { rb.simd with
          v0 := (packSha512State128 curSt).1, v1 := (packSha512State128 curSt).2.1,
          v2 := (packSha512State128 curSt).2.2.1, v3 := (packSha512State128 curSt).2.2.2 } } = rb := by
      dsimp only at hsimd; rw [hsimd]; cases rb; dsimp only at hx1; subst hx1; rfl
    refine Reaches.mono_pre (by rw [hsplit, congrArg regsOwn hrb.symm]; sep_perm)
      (aarch64_sha3_one_block (blk := curBytes.take 128)
        bPtr (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) dqBlk curSt
        (List.length_take_of_le (by omega)) rb
        (ptsTo (bPtr + 128#64) dqBlk (curBytes.drop 128) ∗ R) post hx9 hx8 ?_)
    intro rb1 hsp1 hcsp1 hx30_1 hx0_1 hx8_1 hx9_1 hx1_1 hpstate1 hv14_1 hv15_1 hsimd1
    have hrb1 : rb1 = { rb1 with
        pstate := Carbon.subPState (bPtr + 128#64) (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) } := by
      cases rb1; dsimp only at hpstate1; subst hpstate1; rfl
    rw [congrArg regsOwn hrb1]; sym_branch hbr
    · have hend : bPtr + BitVec.ofNat 64 (128 * (rem + 2)) =
          (bPtr + 128#64) + BitVec.ofNat 64 (128 * (rem + 1)) := by
        rw [Carbon.atomAddr_add_off_add, show 128 + 128 * (rem + 1) = 128 * (rem + 2) by omega]
      refine Reaches.mono_pre (by sep_perm)
        (aarch64_sha3_loop dqBlk rem (bPtr + 128#64) (curBytes.drop 128)
          (sha512CompressState curSt (curBytes.take 128))
          { rb1 with pstate := Carbon.subPState (bPtr + 128#64) (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) }
          (ptsTo bPtr dqBlk (curBytes.take 128) ∗ R) post
          (by rw [List.length_drop]; omega) (by omega)
          hx1_1 (hx8_1.trans hend) hx9_1 hsimd1 ?_)
      intro rb2 hsp2 hcsp2 hx30_2 hx0_2 hv14_2 hv15_2 hv0_2 hv1_2 hv2_2 hv3_2
      have hk := hpost rb2 (hsp2.trans hsp1) (GprCalleeSaved.trans hcsp1 hcsp2)
        (hx30_2.trans hx30_1) (hx0_2.trans hx0_1)
        (hv14_2.trans hv14_1) (hv15_2.trans hv15_1)
      rw [chunks128_cons_of_len hlen, List.foldl_cons] at hk
      refine Reaches.mono_pre ?_ (hk hv0_2 hv1_2 hv2_2 hv3_2)
      rw [hsplit]; sep_perm
    · exfalso; rw [add128_bne_end_true bPtr hbnd] at hbr; cases hbr

/-! ## 3. Top-Level `AbiCallOk` Theorem (`aarch64_sha3_compress_atom_ok`) -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left h

private theorem with_ptsTo_len {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hk : bs.length ≤ 2 ^ 64 → Reaches onExit pc (A ∗ B ∗ C ∗ (D ∗ ptsTo ptr dq bs)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (D ∗ ptsTo ptr dq bs)) post := by
  refine Reaches.assert_pure ?_ hk
  exact Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (ptsTo_length_le ptr dq bs))))

private theorem lsl7_ofNat (n : Nat) :
    (BitVec.ofNat 64 n <<< 7) = BitVec.ofNat 64 (128 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((n % 2 ^ 64) * 128) % 2 ^ 64 = (128 * n) % 2 ^ 64
  rw [Nat.mul_comm 128 n, Nat.mod_mul_mod]

private theorem ofNat_succ_beq_zero_false {m : Nat} (hb : 128 * (m + 1) ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
  apply beq_false_of_ne; intro heq
  have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega

set_option maxHeartbeats 400000 in
/-- `rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom` satisfies `aarch64Sha3CompressSpec`. -/
theorem aarch64_sha3_compress_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ Aarch64Sha3Ctx pl)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id)
      ctx
      (aarch64Sha3CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  refine AbiCallOk.mono_ctx hctx ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [aarch64Sha3CompressSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hblk_len⟩ => ?_
  refine with_ptsTo_len fun hbnd_raw => ?_
  have hbnd : 128 * nBlocks ≤ 2 ^ 64 := by omega
  cases nBlocks with
  | zero =>
    have hrb0 : rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := 0#64 } := by
      cases rb0; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
    have hchunks : chunks128 blocksBytes = [] := chunks128_of_lt _ (by omega)
    rw [congrArg regsOwn hrb0, hchunks, List.foldl_nil, state_ptsTo_split statePtr .full initState]
    dsimp only [Aarch64Sha3Ctx]
    sym_steps to 0x08
    sym_branch
    sym_steps to 0x35c
    sym_ret
  | succ m =>
    have hrb0 : rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := BitVec.ofNat 64 (m + 1) } := by
      cases rb0; dsimp only at hx0 hx1 hx2; subst hx0 hx1 hx2; rfl
    have hext : Aarch64Sha3Ctx pl ⊢
        CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
        Sha512AllIterK pl ∗ Sha512Cst16PtsTo pl := by
      unfold Aarch64Sha3Ctx
      exact sepConj_mono_right _ (Entails.trans
        (sepConj_mono_left _ (roData_lanon_allIterK pl))
        (sepConj_mono_right _ (sha512Cst16Ctx_ptsTo pl)))
    refine Reaches.mono_pre (sepConj_mono_left _ hext) ?_
    rw [congrArg regsOwn hrb0, state_ptsTo_split statePtr .full initState]
    dsimp only [Sha512Cst16PtsTo]
    sym_steps to 0x08
    sym_branch hcbz
    · exfalso; rw [ofNat_succ_beq_zero_false hbnd] at hcbz; cases hcbz
    · sym_stack_alloc 48
      stack_frame split (rb0.sp - 48#64) [16, 16, 16]
      sym_block to 0x64
      rw [lsl7_ofNat]
      sym_bind_regs rbPro
      have hx9_pro : rbPro.x9 =
          pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 240#64 := by
        change (pl.atomAddr _ + 0#64) + 240#64 = _; rw [BitVec.add_zero]; rfl
      refine Reaches.mono_pre (by dsimp only [Sha512Cst16PtsTo]; sep_perm)
        (aarch64_sha3_loop (pl := pl) dqBlk m blocksPtr blocksBytes initState rbPro
          (Sha512Cst16PtsTo pl ∗
           ptsTo (rb0.sp - 48#64) .full
             (Arm64.leBytes64 (rb0.simd.v13.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v12.truncate 64)) ∗
           ptsTo ((rb0.sp - 48#64) + 16#64) .full
             (Arm64.leBytes64 (rb0.simd.v11.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v10.truncate 64)) ∗
           ptsTo ((rb0.sp - 48#64) + 32#64) .full
             (Arm64.leBytes64 (rb0.simd.v9.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v8.truncate 64)) ∗
           StackBelow (rb0.sp - 48#64) 0 ∗
           ptsTo statePtr .full
             (Arm64.leBytes128 (packSha512State128 initState).1 ++
              Arm64.leBytes128 (packSha512State128 initState).2.1) ∗
           ptsTo (statePtr + 32#64) .full
             (Arm64.leBytes128 (packSha512State128 initState).2.2.1 ++
              Arm64.leBytes128 (packSha512State128 initState).2.2.2))
          _ hblk_len hbnd rfl rfl hx9_pro rfl ?_)
      intro rbEnd hspE hcspE hx30E hx0E hv14E hv15E hv0E hv1E hv2E hv3E
      let finSt := (chunks128 blocksBytes).foldl sha512CompressState initState
      let qFin := packSha512State128 finSt
      have hrbE : rbEnd = { rbEnd with
          sp := rb0.sp - 48#64, x30 := rb0.x30, x0 := statePtr,
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29,
          simd := { rbEnd.simd with
            v0 := qFin.1, v1 := qFin.2.1, v2 := qFin.2.2.1, v3 := qFin.2.2.2,
            v14 := rb0.simd.v14, v15 := rb0.simd.v15 } } := by
        rcases hcspE with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29⟩
        cases rbEnd; rename_i simdE; cases simdE
        dsimp only [rbPro, qFin, finSt] at hspE hx30E hx0E hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29
        dsimp only [rbPro, qFin, finSt] at hv14E hv15E hv0E hv1E hv2E hv3E
        subst hspE hx30E hx0E hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29
        subst hv14E hv15E hv0E hv1E hv2E hv3E
        rfl
      rw [congrArg regsOwn hrbE, state_ptsTo_split statePtr .full finSt]
      dsimp only [Sha512Cst16PtsTo]
      sym_steps to 0x35c
      stack_frame join (rb0.sp - 48#64)
      sym_stack_free
      sym_ret

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw
