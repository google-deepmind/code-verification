/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common

/-!
# `SHA3-256(pk)` & Output Packing (`KyberKeyGenPack`)

Proves `kg_trackD_pack_ok : TrackDPackSpec` (`+0x7178 .. +0x7270` of `kyberKeyGenNeonAtom`):
- Carves the 8 relocation-free instruction runs (`4..12` insns each) between the 7 `memcpy`
  and 1 `keccak2_136_06` call sites as private `subAtom`s stepped with `sym_steps`.
- Dispatches all 7 `memcpy` calls via `memcpyUninitSpec` and the `SHA3-256(pk)` call via
  `keccak2_136_06SingleSpec` using `step_call26_fast` and `KyberKeyGenPlacement.veneerAt_none`.
- Assembles `sk = skPke ++ pk ++ SHA3-256(pk) ++ z` at `[sp + 0x1570 .. sp + 0x21d0)`, writes
  `sk ++ pk` to `outPtr`, equates to `kyber1024KeyPair seed.toList`, and consolidates the
  entire `0x6360`-byte frame to `ptsToUninit sp 0x6360`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  bupd_frame_r pure_sepConj_intro_left Reaches_ptsToUninit_va_bound
)
open Carbon.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open CryptoGames.SHA3 (sha3_256List sha3_512List)
open CryptoGames.MLKEM (
  Poly zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith
  sampleVecCbd2 vecDotNtt kyber1024KeyPairWith kyber1024KeyPair toByteVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink step_call26_fast reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccak2_136_06SingleSpec
  keccak2_136_06SingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_keccak ctx_memcpy kgHeaderSep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackDPackSpec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length toByteVec_toList_of_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x7178 .. +0x726c`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def packRegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x7178 0xf8

private theorem packRegionBytes_eq :
    packRegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x7178).take 0xf8 := by
  decide +kernel

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0xf8 := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x7178 + rel)).take len =
      (packRegionBytes.drop rel).take len := by
  rw [packRegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem kg_getD_of_region (k : Nat) (hk : k < 0xf8) :
    kyberKeyGenNeonAtom.bytes.getD (0x7178 + k) 0#8 = packRegionBytes.getD k 0#8 := by
  rw [packRegionBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]

private theorem kg_word32_of_region (rel : Nat) (h : rel + 4 ≤ 0xf8 := by decide) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x7178 + rel) =
      word32OfBytesLE packRegionBytes rel := by
  unfold word32OfBytesLE
  simp only [Nat.add_assoc,
    kg_getD_of_region rel (by omega),
    kg_getD_of_region (rel + 1) (by omega),
    kg_getD_of_region (rel + 2) (by omega),
    kg_getD_of_region (rel + 3) (by omega)]

private def packBlk1Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x7178 0x14
private def packBlk1SubAtom : CodeAtom := subAtom 7201 packBlk1Bytes

private def packBlk2Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x7190 0x14
private def packBlk2SubAtom : CodeAtom := subAtom 7202 packBlk2Bytes

private def packBlk3Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x71a8 0x18
private def packBlk3SubAtom : CodeAtom := subAtom 7203 packBlk3Bytes

private def packBlk4Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x71c4 0x18
private def packBlk4SubAtom : CodeAtom := subAtom 7204 packBlk4Bytes

private def packBlk5Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x71e0 0x10
private def packBlk5SubAtom : CodeAtom := subAtom 7205 packBlk5Bytes

private def packBlk6Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x71f4 0x30
private def packBlk6SubAtom : CodeAtom := subAtom 7206 packBlk6Bytes

private def packBlk7Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x7228 0x30
private def packBlk7SubAtom : CodeAtom := subAtom 7207 packBlk7Bytes

private def packBlk8Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x725c 0x10
private def packBlk8SubAtom : CodeAtom := subAtom 7208 packBlk8Bytes

private theorem packBlk1_eq : packBlk1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x7178).take 0x14 := by
  rw [show (0x7178 : Nat) = 0x7178 + 0 from rfl, kg_drop_take_of_region 0 0x14 (by decide)]; decide +kernel
private theorem packBlk2_eq : packBlk2Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x7190).take 0x14 := by
  rw [show (0x7190 : Nat) = 0x7178 + 0x18 from rfl, kg_drop_take_of_region 0x18 0x14 (by decide)]; decide +kernel
private theorem packBlk3_eq : packBlk3Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x71a8).take 0x18 := by
  rw [show (0x71a8 : Nat) = 0x7178 + 0x30 from rfl, kg_drop_take_of_region 0x30 0x18 (by decide)]; decide +kernel
private theorem packBlk4_eq : packBlk4Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x71c4).take 0x18 := by
  rw [show (0x71c4 : Nat) = 0x7178 + 0x4c from rfl, kg_drop_take_of_region 0x4c 0x18 (by decide)]; decide +kernel
private theorem packBlk5_eq : packBlk5Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x71e0).take 0x10 := by
  rw [show (0x71e0 : Nat) = 0x7178 + 0x68 from rfl, kg_drop_take_of_region 0x68 0x10 (by decide)]; decide +kernel
private theorem packBlk6_eq : packBlk6Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x71f4).take 0x30 := by
  rw [show (0x71f4 : Nat) = 0x7178 + 0x7c from rfl, kg_drop_take_of_region 0x7c 0x30 (by decide)]; decide +kernel
private theorem packBlk7_eq : packBlk7Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x7228).take 0x30 := by
  rw [show (0x7228 : Nat) = 0x7178 + 0xb0 from rfl, kg_drop_take_of_region 0xb0 0x30 (by decide)]; decide +kernel
private theorem packBlk8_eq : packBlk8Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x725c).take 0x10 := by
  rw [show (0x725c : Nat) = 0x7178 + 0xe4 from rfl, kg_drop_take_of_region 0xe4 0x10 (by decide)]; decide +kernel

private theorem kg_call_bl_of_region {off : Nat} (hoff : 0x7178 ≤ off := by decide)
    (hr : (off - 0x7178) + 4 ≤ 0xf8 := by decide)
    (hw : word32OfBytesLE packRegionBytes (off - 0x7178) &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have h : off = 0x7178 + (off - 0x7178) := by omega
  rw [h, kg_word32_of_region (off - 0x7178) hr]
  exact hw

/-! ## 2. Address, Byte-List, & Sub-Atom / Call Helpers -/

private theorem sp_off_len_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x6400 ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]
  omega

private theorem out_off_len_bound {outPtr : BitVec 64} (hbnd : outPtr.toNat + 4736 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 4736 ∧ 0 < len := by decide) :
    (outPtr + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat + off < 2 ^ 64)]
  omega

private theorem bytes32_exists_pair {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ v0 v1 : BitVec 128, bs = leBytes128 v0 ++ leBytes128 v1 := by
  refine ⟨word128OfBytesLE bs 0, word128OfBytesLE (bs.drop 16) 0, ?_⟩
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by simp [h])]
  simp [List.take_of_length_le (by simp [h] : (bs.drop 16).length ≤ 16)]

private theorem range4_map_flatten {α : Type*} (f : Nat → List α) :
    ((List.range 4).map f).flatten = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by
  simp [List.range_succ]

private theorem kyber1024KeyPair_eq_of_vec (seed : List.Vector (BitVec 8) 64) :
    let g := sha3_512List (seed.toList.take 32)
    let rho := g.take 32
    let sigma := (g.drop 32).take 32
    let aMat := sampleMatrixWith sampleNtt 4 rho true
    let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
    let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
    let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
    let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
    let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
    let hPk := sha3_256List pk
    let z := (seed.toList.drop 32).take 32
    kyber1024KeyPair seed.toList = (pk, skPke ++ pk ++ hPk ++ z) := by
  dsimp only [kyber1024KeyPair]
  have hseed : seed.toList.length = 64 := seed.2
  rw [toByteVec_toList_of_length hseed]
  dsimp only [kyber1024KeyPairWith]
  have hrho_len : ((sha3_512List (seed.toList.take 32)).take 32).length = 32 := by
    simp [sha3_512List_length]
  have hz_len : ((seed.toList.drop 32).take 32).length = 32 := by
    simp [hseed]
  have hlen4 (arr : Array Poly) :
      (((List.range 4).map fun i => byteEncode 12 (arr.getD i zeroPoly)).flatten).length = 1536 := by
    rw [range4_map_flatten]
    simp only [List.length_append, byteEncode_length]
  have hpk_len :
      ((((List.range 4).map fun i => byteEncode 12
        ((Array.ofFn (n := 4) fun ⟨i, _⟩ =>
          polyAdd
            (vecDotNtt 4
              ((sampleMatrixWith sampleNtt 4 ((sha3_512List (seed.toList.take 32)).take 32) true).getD i #[])
              ((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt))
            (((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 4).map polyNtt).getD i zeroPoly)).getD i zeroPoly)).flatten) ++
        (sha3_512List (seed.toList.take 32)).take 32).length = 1568 := by
    rw [List.length_append, hlen4, hrho_len]
  have hsk_len :
      ((((List.range 4).map fun i => byteEncode 12
          (((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt).getD i zeroPoly)).flatten) ++
        ((((List.range 4).map fun i => byteEncode 12
          ((Array.ofFn (n := 4) fun ⟨i, _⟩ =>
            polyAdd
              (vecDotNtt 4
                ((sampleMatrixWith sampleNtt 4 ((sha3_512List (seed.toList.take 32)).take 32) true).getD i #[])
                ((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt))
              (((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 4).map polyNtt).getD i zeroPoly)).getD i zeroPoly)).flatten) ++
          (sha3_512List (seed.toList.take 32)).take 32) ++
        sha3_256List
          ((((List.range 4).map fun i => byteEncode 12
            ((Array.ofFn (n := 4) fun ⟨i, _⟩ =>
              polyAdd
                (vecDotNtt 4
                  ((sampleMatrixWith sampleNtt 4 ((sha3_512List (seed.toList.take 32)).take 32) true).getD i #[])
                  ((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 0).map polyNtt))
                (((sampleVecCbd2 4 (((sha3_512List (seed.toList.take 32)).drop 32).take 32) 4).map polyNtt).getD i zeroPoly)).getD i zeroPoly)).flatten) ++
            (sha3_512List (seed.toList.take 32)).take 32) ++
        (seed.toList.drop 32).take 32).length = 3168 := by
    simp only [List.length_append, hlen4, hrho_len, sha3_256List_length, hz_len]
  rw [toByteVec_toList_of_length hpk_len, toByteVec_toList_of_length hsk_len]

private theorem reaches_forget_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ Q) post)
    (hperm : P ⊢ ptsTo addr .full bs ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hu := ptsTo_uninit_of_full addr bs
  rw [hlen] at hu
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)) hcont)

private theorem reaches_with_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post) :
    Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine Reaches.dupl_pers ?_
  rw [show (KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) =
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) by sep_perm]
  exact Reaches.mono_pre (sepConj_mono_left _ (ctx_kyberKeyGenNeon pl)) h

private theorem reaches_drop_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) :=
      by sep_frame) :
    Reaches onExit pc Q post :=
  Reaches.mono_pre (hperm.trans (sepConj_elim_right _ _)) h

private theorem reaches_enter_kg_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hbs : bs = (kyberKeyGenNeonAtom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink kyberKeyGenNeonAtom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ 29396 := by decide +kernel)
    (hrel : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ P) post :=
  reaches_enter_named_subAtom sub hsub kyberKeyGenNeonAtom_len hbs hbody
    hlen4 hstart4 (by decide +kernel) hbnd hrel

private theorem reaches_exit_kg_subAtom {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink kyberKeyGenNeonAtom pl start pl')
    (hend : start + stopOff = endOff := by decide)
    (hcont : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P' := by sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  exact reaches_exit_named_subAtom sub hsub hlink hend hcont rfl

private theorem step_kg_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst src : BitVec 64} {len : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1 = src) (hx2 : rb.x2.toNat = len)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64) (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } :=
      by decide +kernel)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by exact kg_call_bl_of_region)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.symAddr "memcpy") (KyberKeyGenLoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
    AbiCallOk.mono_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ (memcpyUninitSpec dq srcBs).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memcpyUninitSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    have hpure : srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64 :=
      ⟨hlen, hdst_bnd, hsrc_bnd⟩
    sep_frame
  · refine step_call26_fast (memcpyUninitSpec_frameX30 dq srcBs) (ctx_kyberKeyGenNeon pl)
      hrel hven rfl hok rfl rfl rfl hw (by decide)
      (hsp_rb ▸ hsp16) (Nat.zero_le _) Entails.rfl fun rb' hcs => ?_
    dsimp only [memcpyUninitSpec]
    rw [hsp_rb, hx0, hx1]
    refine Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame))
      (by sep_frame) ?_
    exact Reaches.pure_left fun _ => hcont rb' hcs

private theorem step_kg_keccak2_06_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr msgPtr out1 out2 : BitVec 64}
    (dqDesc dqMsg : Dfrac) (msg : List (BitVec 8))
    {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hcap : 1040 ≤ cap)
    (hlen_lt : msg.length < 2 ^ 32)
    (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = out2)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 } :=
      by decide +kernel)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by exact kg_call_bl_of_region)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
         ptsTo msgPtr dqMsg msg ∗
         ptsTo out1 .full (sha3_256List msg) ∗
         ptsTo out2 .full (sha3_256List msg) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dqMsg msg ∗
        ptsToUninit out1 32 ∗ ptsToUninit out2 32 ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id)
      (KyberKeyGenLoadedCtx pl) (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg) :=
    AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_136_06_single_ok onExit dqDesc dqMsg msgPtr msg)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ (keccak2_136_06SingleSpec dqDesc dqMsg msgPtr msg).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [keccak2_136_06SingleSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    have hpure : msg.length < 2 ^ 32 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 := ⟨hlen_lt, hmsg_bnd⟩
    sep_frame
  · refine step_call26_fast (keccak2_136_06SingleSpec_frameX30 dqDesc dqMsg msgPtr msg)
      (ctx_kyberKeyGenNeon pl) hrel hven (by simp [LinkPlacement.targetBase]) hok
      rfl rfl rfl hw (by decide) (hsp_rb ▸ hsp16) hcap Entails.rfl
      fun rb' hcs => ?_
    dsimp only [keccak2_136_06SingleSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

/-! ## 3. Main Theorem (`kg_trackD_pack_ok`) -/

attribute [local irreducible] byteEncode KyberKeyGenLoadedCtx sha3_256List sha3_512List kyber1024KeyPair

/-- Discharges `TrackDPackSpec` (`+0x7178 → +0x7270`). -/
theorem kg_trackD_pack_ok : TrackDPackSpec := by
  constructor
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed rb5 R post
    hsp16 hsp_bnd hrem hrb_sp _hrb_fp hcont
  let d := seed.toList.take 32
  let z := (seed.toList.drop 32).take 32
  let g := sha3_512List d
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  let aMat := sampleMatrixWith sampleNtt 4 rho true
  let sHat := (sampleVecCbd2 4 sigma 0).map polyNtt
  let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
  let tHat : Array Poly := Array.ofFn (n := 4) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 4 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
  let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
  let hPk := sha3_256List pk
  let sk := skPke ++ pk ++ hPk ++ z
  have hseed_len : seed.toList.length = 64 := seed.2
  have hd_len : d.length = 32 := by simp [d, hseed_len]
  have hz_len : z.length = 32 := by simp [z, hseed_len]
  have hz_eq : z = seed.toList.drop 32 := by
    dsimp only [z]; exact List.take_of_length_le (by simp [hseed_len])
  have hg_len : g.length = 64 := sha3_512List_length d
  have hrho_len : rho.length = 32 := by simp [rho, hg_len]
  have hrho_take_len : (rho.take 16).length = 16 := by simp [hrho_len]
  have hrho_drop_len : (rho.drop 16).length = 16 := by simp [hrho_len]
  have hskPke_len : skPke.length = 0x600 := by
    dsimp only [skPke]; rw [range4_map_flatten]; simp only [List.length_append, byteEncode_length]
  have hpk_len : pk.length = 0x620 := by
    dsimp only [pk]; rw [List.length_append, range4_map_flatten]
    simp only [List.length_append, byteEncode_length, hrho_len]
  have hhPk_len : hPk.length = 32 := sha3_256List_length pk
  have hsk_len : sk.length = 0xc60 := by
    simp [sk, hskPke_len, hpk_len, hhPk_len, hz_len]
  -- Extract `outPtr.toNat + 4736 ≤ 2 ^ 64` from `ptsToUninit outPtr 4736`:
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (Reaches_ptsToUninit_va_bound (ptr := outPtr) (len := 4736) (by decide) fun hout_va => ?_)
  have hout_bnd : outPtr.toNat + 4736 ≤ 2 ^ 64 := by
    have hva_lim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Split `ptsToUninit outPtr 4736` (`0xc60 + 0x620`), `[sp + 0x0040 .. sp + 0x5250)`, and
  -- `[sp + 0x5870 .. sp + 0x5bd0)` upfront:
  have hout_split : ptsToUninit outPtr 4736 =
      (ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620) := by
    rw [show (4736 : Nat) = 0xc60 + 0x620 from rfl, ptsToUninit_add (by decide)]
  have h0040_split : ptsToUninit (sp + 0x0040#64) 0x5210 =
      (ptsToUninit (sp + 0x0040#64) 0x0910 ∗
       ptsToUninit (sp + 0x0950#64) 0x0600 ∗
       ptsToUninit (sp + 0x0f50#64) 0x0620 ∗
       ptsToUninit (sp + 0x1570#64) 0x0600 ∗
       ptsToUninit (sp + 0x1b70#64) 0x0620 ∗
       ptsToUninit (sp + 0x2190#64) 0x0040 ∗
       ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
       ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗
       ptsToUninit (sp + 0x29d0#64) 0x0620 ∗
       ptsToUninit (sp + 0x2ff0#64) 0x2260) := by
    rw [show (0x5210 : Nat) =
      0x0910 + (0x0600 + (0x0620 + (0x0600 + (0x0620 + (0x0040 + (0x0020 + (0x07e0 + (0x0620 + 0x2260)))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5870_split : ptsToUninit (sp + 0x5870#64) 0x0360 =
      (ptsToUninit (sp + 0x5870#64) 0x0340 ∗
       ptsToUninit (sp + 0x5bb0#64) 16 ∗
       ptsToUninit (sp + 0x5bc0#64) 16) := by
    rw [show (0x0360 : Nat) = 0x0340 + (16 + 16) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Pull persistent `CodeAtomLoaded kyberKeyGenNeonAtom pl` to the front:
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗
      (StackBelow sp remCap ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 4736 ∗
       kgHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x5210 ∗
       ptsTo (sp + 0x5250#64) .full pk ∗ ptsToUninit (sp + 0x5870#64) 0x0360 ∗
       ptsTo (sp + 0x5bd0#64) .full skPke ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R))
    (by sep_perm) (reaches_with_kg_code ?_)
  -- Block 1 (`+0x7178 .. +0x718c`) + Call 1 (`memcpy(sp + 0x950, sp + 0x5bd0, 0x600)`):
  refine reaches_enter_kg_subAtom (start := 0x7178) (len := 0x14)
    packBlk1SubAtom rfl packBlk1_eq fun pl1 hlink1 => ?_
  cases rb5; dsimp only at hrb_sp; cases hrb_sp.symm
  sym_steps to 0x14
  refine reaches_exit_kg_subAtom packBlk1SubAtom rfl hlink1 (endOff := 0x718c)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 4736 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x5210 ∗
      ptsTo (sp + 0x5250#64) .full pk ∗
      ptsToUninit (sp + 0x5870#64) 0x0360 ∗
      ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) rfl ?_ (by sep_frame)
  rw [hout_split, h0040_split, h5870_split]
  refine step_kg_memcpy_uninit hpl .full skPke (off := 0x718c)
    (dst := sp + 0x0950#64) (src := sp + 0x5bd0#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x718c)) rfl hsp16
    rfl rfl rfl hskPke_len
    (sp_off_len_bound hsp_bnd 0x0950 0x600) (sp_off_len_bound hsp_bnd 0x5bd0 0x600)
    (hcont := fun rb1 hcs1 => ?_)
  have hsp1 : rb1.sp = sp := hcs1.sp_eq
  have hx19_1 : rb1.x19 = sp + 0x0950#64 := hcs1.x19_eq
  -- Block 2 (`+0x7190 .. +0x71a4`) + Call 2 (`memcpy(sp + 0xf50, sp + 0x5250, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x7190) (len := 0x14)
    packBlk2SubAtom rfl packBlk2_eq fun pl2 hlink2 => ?_
  cases rb1; dsimp only at hsp1 hx19_1; cases hsp1.symm; subst hx19_1
  sym_steps to 0x14
  refine reaches_exit_kg_subAtom packBlk2SubAtom rfl hlink2 (endOff := 0x71a4)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x0950#64) .full skPke ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0f50#64) 0x0620 ∗
      ptsToUninit (sp + 0x1570#64) 0x0600 ∗ ptsToUninit (sp + 0x1b70#64) 0x0620 ∗
      ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x29d0#64) 0x0620 ∗
      ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsTo (sp + 0x5250#64) .full pk ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) rfl ?_ (by sep_frame)
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71a4)
    (dst := sp + 0x0f50#64) (src := sp + 0x5250#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71a4)) rfl hsp16
    rfl rfl rfl hpk_len
    (sp_off_len_bound hsp_bnd 0x0f50 0x620) (sp_off_len_bound hsp_bnd 0x5250 0x620)
    (hcont := fun rb2 hcs2 => ?_)
  have hsp2 : rb2.sp = sp := hcs2.sp_eq
  have hx19_2 : rb2.x19 = sp + 0x0950#64 := hcs2.x19_eq
  have hx20_2 : rb2.x20 = 0x620#64 := hcs2.x20_eq
  -- Block 3 (`+0x71a8 .. +0x71c0`) + Call 3 (`memcpy(sp + 0x1570, sp + 0x950, 0x600)`):
  refine reaches_enter_kg_subAtom (start := 0x71a8) (len := 0x18)
    packBlk3SubAtom rfl packBlk3_eq fun pl3 hlink3 => ?_
  cases rb2; dsimp only at hsp2 hx19_2 hx20_2; cases hsp2.symm; subst hx19_2 hx20_2
  sym_steps to 0x18
  refine reaches_exit_kg_subAtom packBlk3SubAtom rfl hlink3 (endOff := 0x71c0)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x0f50#64) .full pk ∗ ptsTo (sp + 0x5250#64) .full pk ∗
      ptsTo (sp + 0x0950#64) .full skPke ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗
      ptsToUninit (sp + 0x1570#64) 0x0600 ∗ ptsToUninit (sp + 0x1b70#64) 0x0620 ∗
      ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x29d0#64) 0x0620 ∗
      ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) rfl ?_ (by sep_frame)
  refine step_kg_memcpy_uninit hpl .full skPke (off := 0x71c0)
    (dst := sp + 0x1570#64) (src := sp + 0x0950#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x71c0)) rfl hsp16
    rfl rfl rfl hskPke_len
    (sp_off_len_bound hsp_bnd 0x1570 0x600) (sp_off_len_bound hsp_bnd 0x0950 0x600)
    (hcont := fun rb3 hcs3 => ?_)
  have hsp3 : rb3.sp = sp := hcs3.sp_eq
  have hx19_3 : rb3.x19 = sp + 0x0950#64 := hcs3.x19_eq
  have hx20_3 : rb3.x20 = 0x620#64 := hcs3.x20_eq
  have hx21_3 : rb3.x21 = sp + 0x1570#64 := hcs3.x21_eq
  -- Block 4 (`+0x71c4 .. +0x71dc`) + Call 4 (`memcpy(sp + 0x29d0, sp + 0xf50, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x71c4) (len := 0x18)
    packBlk4SubAtom rfl packBlk4_eq fun pl4 hlink4 => ?_
  cases rb3; dsimp only at hsp3 hx19_3 hx20_3 hx21_3; cases hsp3.symm; subst hx19_3 hx20_3 hx21_3
  sym_steps to 0x18
  refine reaches_exit_kg_subAtom packBlk4SubAtom rfl hlink4 (endOff := 0x71dc)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x1570#64) .full skPke ∗ ptsTo (sp + 0x0950#64) .full skPke ∗
      ptsTo (sp + 0x0f50#64) .full pk ∗ ptsTo (sp + 0x5250#64) .full pk ∗
      ptsTo (sp + 0x5bd0#64) .full skPke ∗ ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗
      ptsToUninit (sp + 0x1b70#64) 0x0620 ∗
      ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x29d0#64) 0x0620 ∗
      ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) rfl ?_ (by sep_frame)
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71dc)
    (dst := sp + 0x29d0#64) (src := sp + 0x0f50#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71dc)) rfl hsp16
    rfl rfl rfl hpk_len
    (sp_off_len_bound hsp_bnd 0x29d0 0x620) (sp_off_len_bound hsp_bnd 0x0f50 0x620)
    (hcont := fun rb4 hcs4 => ?_)
  have hsp4 : rb4.sp = sp := hcs4.sp_eq
  have hx19_4 : rb4.x19 = sp + 0x29d0#64 := hcs4.x19_eq
  have hx20_4 : rb4.x20 = 0x620#64 := hcs4.x20_eq
  have hx21_4 : rb4.x21 = sp + 0x1570#64 := hcs4.x21_eq
  -- Block 5 (`+0x71e0 .. +0x71f0`) + Call 5 (`memcpy(sp + 0x1b70, sp + 0x29d0, 0x620)`):
  refine reaches_enter_kg_subAtom (start := 0x71e0) (len := 0x10)
    packBlk5SubAtom rfl packBlk5_eq fun pl5 hlink5 => ?_
  cases rb4; dsimp only at hsp4 hx19_4 hx20_4 hx21_4; cases hsp4.symm; subst hx19_4 hx20_4 hx21_4
  sym_steps to 0x10
  refine reaches_exit_kg_subAtom packBlk5SubAtom rfl hlink5 (endOff := 0x71f0)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x29d0#64) .full pk ∗ ptsTo (sp + 0x0f50#64) .full pk ∗
      ptsTo (sp + 0x1570#64) .full skPke ∗ ptsTo (sp + 0x0950#64) .full skPke ∗
      ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗
      ptsToUninit (sp + 0x1b70#64) 0x0620 ∗
      ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) rfl ?_ (by sep_frame)
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x71f0)
    (dst := sp + 0x1b70#64) (src := sp + 0x29d0#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x71f0)) rfl hsp16
    rfl rfl rfl hpk_len
    (sp_off_len_bound hsp_bnd 0x1b70 0x620) (sp_off_len_bound hsp_bnd 0x29d0 0x620)
    (hcont := fun rb5a hcs5a => ?_)
  have hsp5 : rb5a.sp = sp := hcs5a.sp_eq
  have hx19_5 : rb5a.x19 = sp + 0x29d0#64 := hcs5a.x19_eq
  have hx20_5 : rb5a.x20 = 0x620#64 := hcs5a.x20_eq
  -- Forget `[sp + 0x0950 .. sp + 0x0f50)` (`skPke`) so Block 6 can write the 32-B slice-pair descriptor:
  refine reaches_forget_at hskPke_len (addr := sp + 0x0950#64) ?_
  have h0950_split : ptsToUninit (sp + 0x0950#64) 0x600 =
      (ptsToUninit (sp + 0x0950#64) 8 ∗ ptsToUninit (sp + 0x0958#64) 8 ∗
       ptsToUninit (sp + 0x0960#64) 8 ∗ ptsToUninit (sp + 0x0968#64) 8 ∗
       ptsToUninit (sp + 0x0970#64) 0x5e0) := by
    rw [show (0x600 : Nat) = 8 + (8 + (8 + (8 + 0x5e0))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h0950_split]
  -- Block 6 (`+0x71f4 .. +0x7224`) + Call 6 (`keccak2_136_06(sp + 0x950, sp + 0x5bb0, sp + 0x21d0)`):
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb5a ∗
      ptsToUninit (sp + 0x0950#64) 8 ∗ ptsToUninit (sp + 0x0958#64) 8 ∗
      ptsToUninit (sp + 0x0960#64) 8 ∗ ptsToUninit (sp + 0x0968#64) 8 ∗
      ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo (sp + 0x1b70#64) .full pk ∗ ptsTo (sp + 0x29d0#64) .full pk ∗
       ptsTo (sp + 0x0f50#64) .full pk ∗ ptsTo (sp + 0x1570#64) .full skPke ∗
       ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
       ptsTo seedPtr dqSeed seed.toList ∗
       ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
       kgHeaderSep sp seedPtr outPtr rho ∗
       ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
       ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
       ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
       ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R))
    (by sep_frame) ?_
  refine reaches_enter_kg_subAtom (start := 0x71f4) (len := 0x30)
    packBlk6SubAtom rfl packBlk6_eq fun pl6 hlink6 => ?_
  cases rb5a; dsimp only at hsp5 hx19_5 hx20_5; cases hsp5.symm; subst hx19_5 hx20_5
  sym_steps to 0x30
  have hdesc_merge :
      (ptsTo (sp + 0x0950#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0958#64) .full (leBytes64 0x620#64) ∗
       ptsTo (sp + 0x0960#64) .full (leBytes64 (sp + 0x29d0#64)) ∗
       ptsTo (sp + 0x0968#64) .full (leBytes64 0x620#64)) =
      ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) := by
    unfold keccakSlicePairBytes
    rw [hpk_len]
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kg_subAtom packBlk6SubAtom rfl hlink6 (endOff := 0x7224)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) ∗
      ptsTo (sp + 0x5bb0#64) .full (leBytes128 0#128) ∗
      ptsTo (sp + 0x5bc0#64) .full (leBytes128 0#128) ∗
      ptsTo (sp + 0x1b70#64) .full pk ∗ ptsTo (sp + 0x29d0#64) .full pk ∗
      ptsTo (sp + 0x0f50#64) .full pk ∗ ptsTo (sp + 0x1570#64) .full skPke ∗
      ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      kgHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
      ptsToUninit (sp + 0x2190#64) 0x0040 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R)
    rfl ?_ (by rw [← hdesc_merge]; sep_frame)
  refine reaches_forget_at (Carbon.length_leBytes128 0#128) (addr := sp + 0x5bb0#64) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 0#128) (addr := sp + 0x5bc0#64) ?_
  have h5bb0_merge : (ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16) =
      ptsToUninit (sp + 0x5bb0#64) 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn _ ∗ KyberKeyGenLoadedCtx pl ∗
      (StackBelow sp remCap ∗
       ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) ∗
       ptsTo (sp + 0x29d0#64) .full pk ∗
       ptsToUninit (sp + 0x5bb0#64) 32 ∗ ptsToUninit (sp + 0x21d0#64) 0x0020 ∗
       ptsTo (sp + 0x1b70#64) .full pk ∗ ptsTo (sp + 0x0f50#64) .full pk ∗
       ptsTo (sp + 0x1570#64) .full skPke ∗
       ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
       ptsTo seedPtr dqSeed seed.toList ∗
       ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
       kgHeaderSep sp seedPtr outPtr rho ∗
       ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
       ptsToUninit (sp + 0x2190#64) 0x0040 ∗
       ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
       ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R))
    (by rw [← h5bb0_merge]; sep_frame) ?_
  refine step_kg_keccak2_06_single hk .full .full pk (off := 0x7224) (cap := remCap)
    (descPtr := sp + 0x0950#64) (msgPtr := sp + 0x29d0#64)
    (out1 := sp + 0x5bb0#64) (out2 := sp + 0x21d0#64)
    (hpl.veneerAt_none (off := 0x7224)) rfl hsp16 (by omega)
    (by rw [hpk_len]; decide) (by rw [hpk_len]; exact sp_off_len_bound hsp_bnd 0x29d0 0x620)
    rfl rfl rfl
    (hcont := fun rb6 hcs6 => ?_)
  have hsp6 : rb6.sp = sp := hcs6.sp_eq
  -- Block 7 (`+0x7228 .. +0x7258`) + Call 7 (`memcpy(outPtr + 0xc60, sp + 0x29d0, 0x620)`):
  rcases bytes32_exists_pair hhPk_len with ⟨vh0, vh1, hhPk_pair⟩
  rcases bytes32_exists_pair hz_len with ⟨vz0, vz1, hz_pair⟩
  have hhdr_pair :
      (ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
       ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr)) =
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr ++ leBytes64 outPtr) := by
    rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_split : ptsTo (sp + 0x5bb0#64) .full hPk =
      (ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1)) := by
    rw [hhPk_pair, ptsTo_append (by simp), Carbon.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hseed_split : ptsTo seedPtr dqSeed seed.toList =
      (ptsTo seedPtr dqSeed d ∗
       ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0 ++ leBytes128 vz1)) := by
    have hs64 : seed.toList = d ++ (leBytes128 vz0 ++ leBytes128 vz1) := by
      rw [← hz_pair, hz_eq]; exact (List.take_append_drop 32 seed.toList).symm
    rw [hs64, ptsTo_append (by simp [hd_len]), hd_len]
  have h2190_split : ptsToUninit (sp + 0x2190#64) 0x0040 =
      (ptsToUninit (sp + 0x2190#64) 16 ∗ ptsToUninit (sp + 0x21a0#64) 16 ∗
       ptsToUninit (sp + 0x21b0#64) 16 ∗ ptsToUninit (sp + 0x21c0#64) 16) := by
    change ptsToUninit (sp + 0x2190#64) (16 + (16 + (16 + 16))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb6 ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr ++ leBytes64 outPtr) ∗
      ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗
      ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1) ∗
      ptsTo (seedPtr + 0x20#64) dqSeed (leBytes128 vz0 ++ leBytes128 vz1) ∗
      ptsToUninit (sp + 0x2190#64) 16 ∗ ptsToUninit (sp + 0x21a0#64) 16 ∗
      ptsToUninit (sp + 0x21b0#64) 16 ∗ ptsToUninit (sp + 0x21c0#64) 16 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) ∗
       ptsTo (sp + 0x29d0#64) .full pk ∗ ptsTo (sp + 0x21d0#64) .full hPk ∗
       ptsTo (sp + 0x1b70#64) .full pk ∗ ptsTo (sp + 0x0f50#64) .full pk ∗
       ptsTo (sp + 0x1570#64) .full skPke ∗
       ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
       ptsTo seedPtr dqSeed d ∗
       ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
       ptsTo sp .full (rho.drop 16) ∗ ptsTo (sp + 0x0010#64) .full (rho.take 16) ∗
       ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
       ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
       ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
       ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
       ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R))
    (by
      unfold kgHeaderSep
      rw [hhPk_split, hseed_split, h2190_split, ← hhdr_pair]
      sep_frame) ?_
  refine reaches_enter_kg_subAtom (start := 0x7228) (len := 0x30)
    packBlk7SubAtom rfl packBlk7_eq fun pl7 hlink7 => ?_
  cases rb6; dsimp only at hsp6; cases hsp6.symm
  sym_steps to 0x30
  have hsk_merge :
      (ptsTo (sp + 0x1570#64) .full skPke ∗
       ptsTo (sp + 0x1b70#64) .full pk ∗
       ptsTo (sp + 0x2190#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x21a0#64) .full (leBytes128 vh1) ∗
       ptsTo (sp + 0x21b0#64) .full (leBytes128 vz0) ∗
       ptsTo (sp + 0x21c0#64) .full (leBytes128 vz1)) =
      ptsTo (sp + 0x1570#64) .full sk := by
    have hsk_eq : sk = skPke ++ (pk ++ (leBytes128 vh0 ++ (leBytes128 vh1 ++
        (leBytes128 vz0 ++ leBytes128 vz1)))) := by
      dsimp only [sk]; rw [hhPk_pair, hz_pair]; simp [List.append_assoc]
    rw [hsk_eq,
        ptsTo_append (bs1 := skPke) (by simp [hskPke_len, hpk_len]),
        ptsTo_append (bs1 := pk) (by simp [hpk_len]),
        ptsTo_append (bs1 := leBytes128 vh0) (by simp),
        ptsTo_append (bs1 := leBytes128 vh1) (by simp),
        ptsTo_append (bs1 := leBytes128 vz0) (by simp)]
    simp only [hskPke_len, hpk_len, Carbon.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kg_subAtom packBlk7SubAtom rfl hlink7 (endOff := 0x7258)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x1570#64) .full sk ∗
      ptsTo (sp + 0x29d0#64) .full pk ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗ ptsToUninit (outPtr + 0xc60#64) 0x620 ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr ++ leBytes64 outPtr) ∗
      ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗
      ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1) ∗
      ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) ∗
      ptsTo (sp + 0x21d0#64) .full hPk ∗
      ptsTo (sp + 0x0f50#64) .full pk ∗
      ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo sp .full (rho.drop 16) ∗ ptsTo (sp + 0x0010#64) .full (rho.take 16) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R)
    rfl ?_ (by rw [hseed_split, ← hsk_merge]; sep_frame)
  refine step_kg_memcpy_uninit hpl .full pk (off := 0x7258)
    (dst := outPtr + 0xc60#64) (src := sp + 0x29d0#64) (len := 0x620)
    (hpl.veneerAt_none (off := 0x7258)) rfl hsp16
    rfl rfl rfl hpk_len
    (out_off_len_bound hout_bnd 0xc60 0x620) (sp_off_len_bound hsp_bnd 0x29d0 0x620)
    (hcont := fun rb7 hcs7 => ?_)
  have hsp7 : rb7.sp = sp := hcs7.sp_eq
  have hx19_7 : rb7.x19 = outPtr := hcs7.x19_eq
  -- Block 8 (`+0x725c .. +0x726c`) + Call 8 (`memcpy(outPtr, sp + 0x1570, 0xc60)`):
  refine reaches_enter_kg_subAtom (start := 0x725c) (len := 0x10)
    packBlk8SubAtom rfl packBlk8_eq fun pl8 hlink8 => ?_
  cases rb7; dsimp only at hsp7 hx19_7; cases hsp7.symm; cases hx19_7.symm
  sym_steps to 0x10
  refine reaches_exit_kg_subAtom packBlk8SubAtom rfl hlink8 (endOff := 0x726c)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (outPtr + 0xc60#64) .full pk ∗ ptsTo (sp + 0x29d0#64) .full pk ∗
      ptsTo (sp + 0x1570#64) .full sk ∗ ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 0xc60 ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr ++ leBytes64 outPtr) ∗
      ptsTo (sp + 0x5bb0#64) .full (leBytes128 vh0) ∗
      ptsTo (sp + 0x5bc0#64) .full (leBytes128 vh1) ∗
      ptsTo (sp + 0x0950#64) .full (keccakSlicePairBytes (sp + 0x29d0#64) pk.length (sp + 0x29d0#64) pk.length) ∗
      ptsTo (sp + 0x21d0#64) .full hPk ∗
      ptsTo (sp + 0x0f50#64) .full pk ∗
      ptsTo (sp + 0x5250#64) .full pk ∗ ptsTo (sp + 0x5bd0#64) .full skPke ∗
      ptsTo sp .full (rho.drop 16) ∗ ptsTo (sp + 0x0010#64) .full (rho.take 16) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
      ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
      ptsToUninit (sp + 0x5870#64) 0x0340 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R)
    rfl ?_ (by sep_frame)
  refine step_kg_memcpy_uninit hpl .full sk (off := 0x726c)
    (dst := outPtr) (src := sp + 0x1570#64) (len := 0xc60)
    (hpl.veneerAt_none (off := 0x726c)) rfl hsp16
    rfl rfl rfl hsk_len
    (by omega) (sp_off_len_bound hsp_bnd 0x1570 0xc60)
    (hcont := fun rb8 hcs8 => ?_)
  have hsp8 : rb8.sp = sp := hcs8.sp_eq
  -- Merge `[outPtr .. outPtr + 4736)` = `sk ++ pk`, forget stack slots, and close `+0x7270`:
  have hout_merge :
      (ptsTo outPtr .full sk ∗ ptsTo (outPtr + 0xc60#64) .full pk) =
      ptsTo outPtr .full (sk ++ pk) := by
    rw [ptsTo_append (bs1 := sk) (bs2 := pk) (by simp [hsk_len, hpk_len]), hsk_len]
  refine reaches_forget_at hrho_drop_len (addr := sp) ?_
  refine reaches_forget_at hrho_take_len (addr := sp + 0x0010#64) ?_
  refine reaches_forget_at (Carbon.Pure.leBytes64_length (sp + 0x51d0#64)) (addr := sp + 0x0020#64) ?_
  refine reaches_forget_at
    (by simp : (leBytes64 seedPtr ++ leBytes64 outPtr).length = 16) (addr := sp + 0x0028#64) ?_
  refine reaches_forget_at (Carbon.Pure.leBytes64_length (sp + 0x49d0#64)) (addr := sp + 0x0038#64) ?_
  refine reaches_forget_at
    (KeccakNeonSpec.keccakSlicePairBytes_length _ _ _ _) (addr := sp + 0x0950#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x0f50#64) ?_
  refine reaches_forget_at hsk_len (addr := sp + 0x1570#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x21d0#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x29d0#64) ?_
  refine reaches_forget_at hpk_len (addr := sp + 0x5250#64) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 vh0) (addr := sp + 0x5bb0#64) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 vh1) (addr := sp + 0x5bc0#64) ?_
  refine reaches_forget_at hskPke_len (addr := sp + 0x5bd0#64) ?_
  have hstack_merge : ptsToUninit sp 0x6360 =
      (ptsToUninit sp 16 ∗ ptsToUninit (sp + 0x0010#64) 16 ∗
       ptsToUninit (sp + 0x0020#64) 8 ∗ ptsToUninit (sp + 0x0028#64) 16 ∗
       ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 0x0910 ∗
       ptsToUninit (sp + 0x0950#64) 32 ∗ ptsToUninit (sp + 0x0970#64) 0x05e0 ∗
       ptsToUninit (sp + 0x0f50#64) 0x0620 ∗ ptsToUninit (sp + 0x1570#64) 0x0c60 ∗
       ptsToUninit (sp + 0x21d0#64) 32 ∗ ptsToUninit (sp + 0x21f0#64) 0x07e0 ∗
       ptsToUninit (sp + 0x29d0#64) 0x0620 ∗ ptsToUninit (sp + 0x2ff0#64) 0x2260 ∗
       ptsToUninit (sp + 0x5250#64) 0x0620 ∗ ptsToUninit (sp + 0x5870#64) 0x0340 ∗
       ptsToUninit (sp + 0x5bb0#64) 16 ∗ ptsToUninit (sp + 0x5bc0#64) 16 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0600 ∗ ptsToUninit (sp + 0x61d0#64) 0x0190) := by
    rw [show (0x6360 : Nat) =
      16 + (16 + (8 + (16 + (8 + (0x0910 + (32 + (0x05e0 + (0x0620 + (0x0c60 +
      (32 + (0x07e0 + (0x0620 + (0x2260 + (0x0620 + (0x0340 + (16 + (16 +
      (0x0600 + 0x0190)))))))))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hkp := kyber1024KeyPair_eq_of_vec seed
  have hcont' := hcont rb8 hsp8
  rw [hkp] at hcont'
  refine reaches_drop_kg_code hcont' ?_
  rw [hstack_merge, ← hout_merge]
  sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenPack
