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
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac

/-!
# `ByteEncode_12` Serialization of `tHat` and `sHat` (`KyberKeyGenEncode`)

Proves `+0x6e3c .. +0x7178` of `kyberKeyGenNeonAtom`: unswaps `rho` halves from `kgHeaderSep` into
`[sp+0x51d0..sp+0x51f0)` and runs the two rolled `4`-iteration × `16`-chunk NEON `ByteEncode_12`
loops (`+0x6e94..+0x6fdc` for `tHat`, `+0x7030..+0x7178` for `sHat`), appending `rho` to form
`pk = ByteEncode_12(tHat) ‖ rho` at `sp+0x5250` and `skPke = ByteEncode_12(sHat)` at `sp+0x5bd0`.

- Slices `+0x6e3c..+0x7178` at the 6 `memset`/`memcpy` `bl` sites into small relocation-free
  sub-atoms (`4..38` insns), sharing the byte-identical 27-insn `384`-byte zero-init sub-atom
  between both outer loops.
- Proves each inner 16-iter `serialize_12` loop via `FromSeedEncodeSer.step_ser12_16_iters`
  and `Ntt768Step.ntt768_chunk_steps` + `detach_let_vals`.
- Proves one single-iteration lemma per outer `Fin 4` loop and composes 4 times.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepConj_elim_right
)
open Carbon.ObjLink (
  CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt step_atom_call26_frameX30
)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok
  memcpyUninitSpec memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open CryptoGames.MLKEM (mlkemQ Poly Poly16 zeroPoly byteEncode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink poly32Bytes poly32Bytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (
  ser12PairBytes merge_ptsTo24_ser12
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (
  dstUninit24 step_ser12_16_iters
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq add_off_bv64 bytes32_exists_pair reaches_bupd_at reaches_forget_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans (
  ptsToUninit_384_eq_slots24 slots24_zero_eq_ptsTo_384
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memset ctx_memcpy
  kgHeaderSep polyVec4Sep polyVec4Sep_to_uninit Vec4Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackDEncodeSpec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Sub-Atom Slices & Basic Combinators -/

private theorem kgNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def kgPre1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6e3c 0x24
private def kgPre1SubAtom : CodeAtom := subAtom 4600 kgPre1Bytes

private def kgInit1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6e64 0x30
private def kgInit1SubAtom : CodeAtom := subAtom 4601 kgInit1Bytes

private def kgZeroBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6e94 0x6c
private def kgZeroSubAtom : CodeAtom := subAtom 4602 kgZeroBytes

private def kgSer1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6f00 0x98
private def kgSer1SubAtom : CodeAtom := subAtom 4603 kgSer1Bytes

private def kgMid1aBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6f98 0x18
private def kgMid1aSubAtom : CodeAtom := subAtom 4604 kgMid1aBytes

private def kgMid1bBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6fb4 0x10
private def kgMid1bSubAtom : CodeAtom := subAtom 4605 kgMid1bBytes

private def kgTail1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6fc8 0x14
private def kgTail1SubAtom : CodeAtom := subAtom 4606 kgTail1Bytes

private def kgPre2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6fdc 0x28
private def kgPre2SubAtom : CodeAtom := subAtom 4607 kgPre2Bytes

private def kgInit2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x7008 0x28
private def kgInit2SubAtom : CodeAtom := subAtom 4608 kgInit2Bytes

private def kgSer2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x709c 0x98
private def kgSer2SubAtom : CodeAtom := subAtom 4609 kgSer2Bytes

private def kgMid2aBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x7134 0x18
private def kgMid2aSubAtom : CodeAtom := subAtom 4610 kgMid2aBytes

private def kgMid2bBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x7150 0x10
private def kgMid2bSubAtom : CodeAtom := subAtom 4611 kgMid2bBytes

private def kgTail2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x7164 0x14
private def kgTail2SubAtom : CodeAtom := subAtom 4612 kgTail2Bytes

private def kgEncodeWindowBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6e3c 0x33c

private theorem kgEncodeWindowBytes_eq :
    kgEncodeWindowBytes = (kyberKeyGenNeonAtom.bytes.drop 0x6e3c).take 0x33c := by
  decide +kernel

private theorem list_drop_take_of_window {α : Type} (xs w : List α)
    (base win rel len : Nat) (hw : w = (xs.drop base).take win) (hrel : rel + len ≤ win) :
    (xs.drop (base + rel)).take len = (w.drop rel).take len := by
  rw [hw, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem list_getD_of_window {α : Type} (xs w : List α) (d : α)
    (base win idx : Nat) (hw : w = (xs.drop base).take win) (hidx : idx < win) :
    xs.getD (base + idx) d = w.getD idx d := by
  rw [hw, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hidx, List.getElem?_drop]

private theorem word32_of_window (xs w : List (BitVec 8)) (base win rel : Nat)
    (hw : w = (xs.drop base).take win) (hrel : rel + 4 ≤ win) :
    word32OfBytesLE xs (base + rel) = word32OfBytesLE w rel := by
  unfold word32OfBytesLE
  have h0 := list_getD_of_window xs w 0#8 base win rel hw (by omega)
  have h1 := list_getD_of_window xs w 0#8 base win (rel + 1) hw (by omega)
  have h2 := list_getD_of_window xs w 0#8 base win (rel + 2) hw (by omega)
  have h3 := list_getD_of_window xs w 0#8 base win (rel + 3) hw (by omega)
  simp only [Nat.add_assoc] at h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

private theorem kg_slice_eq {bs : List (BitVec 8)} {off rel len : Nat}
    (hoff : off = 0x6e3c + rel := by decide) (hrel : rel + len ≤ 0x33c := by decide)
    (h : bs = (kgEncodeWindowBytes.drop rel).take len := by decide +kernel) :
    bs = (kyberKeyGenNeonAtom.bytes.drop off).take len := by
  rw [hoff, list_drop_take_of_window _ _ 0x6e3c 0x33c rel len kgEncodeWindowBytes_eq hrel]
  exact h

private theorem kg_bl_word_eq {off rel : Nat}
    (hoff : off = 0x6e3c + rel := by decide) (hrel : rel + 4 ≤ 0x33c := by decide)
    (h : word32OfBytesLE kgEncodeWindowBytes rel &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [hoff, word32_of_window _ _ 0x6e3c 0x33c rel kgEncodeWindowBytes_eq hrel]
  exact h

private theorem kgZeroBytes_eq_loop2 :
    kgZeroBytes = (kyberKeyGenNeonAtom.bytes.drop 0x7030).take 0x6c := kg_slice_eq (rel := 0x1f4)

private theorem byteEncode12_len (f : Poly) : (byteEncode 12 f).length = 0x180 :=
  byteEncode_length 12 f

private theorem replicate_0x600_len : (List.replicate 0x600 (0#8 : BitVec 8)).length = 0x600 :=
  List.length_replicate

private theorem kgPre1Bytes_eq : kgPre1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x6e3c).take 0x24 := kg_slice_eq (rel := 0x000)
private theorem kgInit1Bytes_eq : kgInit1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x6e64).take 0x30 := kg_slice_eq (rel := 0x028)
private theorem kgZeroBytes_eq : kgZeroBytes = (kyberKeyGenNeonAtom.bytes.drop 0x6e94).take 0x6c := kg_slice_eq (rel := 0x058)
private theorem kgSer1Bytes_eq : kgSer1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x6f00).take 0x98 := kg_slice_eq (rel := 0x0c4)
private theorem kgMid1aBytes_eq : kgMid1aBytes = (kyberKeyGenNeonAtom.bytes.drop 0x6f98).take 0x18 := kg_slice_eq (rel := 0x15c)
private theorem kgMid1bBytes_eq : kgMid1bBytes = (kyberKeyGenNeonAtom.bytes.drop 0x6fb4).take 0x10 := kg_slice_eq (rel := 0x178)
private theorem kgTail1Bytes_eq : kgTail1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x6fc8).take 0x14 := kg_slice_eq (rel := 0x18c)
private theorem kgPre2Bytes_eq : kgPre2Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x6fdc).take 0x28 := kg_slice_eq (rel := 0x1a0)
private theorem kgInit2Bytes_eq : kgInit2Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x7008).take 0x28 := kg_slice_eq (rel := 0x1cc)
private theorem kgSer2Bytes_eq : kgSer2Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x709c).take 0x98 := kg_slice_eq (rel := 0x260)
private theorem kgMid2aBytes_eq : kgMid2aBytes = (kyberKeyGenNeonAtom.bytes.drop 0x7134).take 0x18 := kg_slice_eq (rel := 0x2f8)
private theorem kgMid2bBytes_eq : kgMid2bBytes = (kyberKeyGenNeonAtom.bytes.drop 0x7150).take 0x10 := kg_slice_eq (rel := 0x314)
private theorem kgTail2Bytes_eq : kgTail2Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x7164).take 0x14 := kg_slice_eq (rel := 0x328)

private theorem kg_bl_6e60_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x6e60 &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x024)
private theorem kg_bl_6fb0_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x6fb0 &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x174)
private theorem kg_bl_6fc4_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x6fc4 &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x188)
private theorem kg_bl_7004_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x7004 &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x1c8)
private theorem kg_bl_714c_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x714c &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x310)
private theorem kg_bl_7160_w : word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x7160 &&& 0xfc000000#32 = 0x94000000#32 := kg_bl_word_eq (rel := 0x324)

private theorem kg_sp_add_toNat {sp : BitVec 64} {off : Nat}
    (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64) (hoff : off < 0x6400 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]

private theorem kg_sp_off_len_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x6400 ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [kg_sp_add_toNat hbnd (by omega)]; omega

private theorem kgCtx_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) :
    AbiCallOk onExit (pl.symAddr "memset") (KyberKeyGenLoadedCtx pl) memsetUninitSpec :=
  AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)

private theorem kgCtx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (KyberKeyGenLoadedCtx pl) (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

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
  FromSeedSubBase.reaches_enter_named_subAtom sub hsub kgNeonAtom_len hbs hbody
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
  exact FromSeedSubBase.reaches_exit_named_subAtom sub hsub hlink hend hcont rfl

private theorem subLink_pc_sub {atom : CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} {delta target : BitVec 64} (sub : CodeAtom)
    (h : SubLink atom pl brOff pl')
    (heq : BitVec.ofNat 64 brOff - delta = target := by decide +kernel) :
    pl'.atomAddr sub.id - delta = pl.atomAddr atom.id + target := by
  rw [BitVec.sub_eq_add_neg]
  exact h.pc_step sub (by rw [← BitVec.sub_eq_add_neg]; exact heq)

private def KgKeep (sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x29 = sp + 0x63a0#64 ∧
  rb.x19 = x19v ∧ rb.x20 = x20v ∧ rb.x21 = x21v ∧ rb.x22 = x22v ∧
  rb.x23 = x23v ∧ rb.x24 = x24v ∧ rb.x25 = x25v ∧ rb.x26 = x26v

private theorem kgKeep_of_cs {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64}
    {rb rb' : MachineRegs}
    (hk : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hcs : CalleeSavedPreserved rb rb') :
    KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' :=
  ⟨hcs.sp_eq.trans hk.1, hcs.x29_eq.trans hk.2.1, hcs.x19_eq.trans hk.2.2.1,
   hcs.x20_eq.trans hk.2.2.2.1, hcs.x21_eq.trans hk.2.2.2.2.1,
   hcs.x22_eq.trans hk.2.2.2.2.2.1, hcs.x23_eq.trans hk.2.2.2.2.2.2.1,
   hcs.x24_eq.trans hk.2.2.2.2.2.2.2.1, hcs.x25_eq.trans hk.2.2.2.2.2.2.2.2.1,
   hcs.x26_eq.trans hk.2.2.2.2.2.2.2.2.2⟩

private theorem step_kg_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst : BitVec 64} {len : Nat}
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hx0 : rb.x0 = dst)
    (hx1 : rb.x1.truncate 8 = 0#8)
    (hx2 : rb.x2.toNat = len)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off = some r := by rfl)
    (htgt : r.target = .sym "memset" false := by rfl)
    (hkind : r.kind = .call26 := by rfl)
    (hadd : r.addend = 0 := by rfl)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel)
    (hnext : off + 4 = nextOff := by rfl)
    (hcont : ∀ rb' : MachineRegs, KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.callTarget kyberKeyGenNeonAtom.id off r.target)
      (KyberKeyGenLoadedCtx pl) memsetUninitSpec := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven, htgt]
    exact kgCtx_memset_uninit_ok hpl
  have hsp_rb : rb.sp = sp := hkeep.1
  have hsp_al : rb.sp.toNat % 16 = 0 := hsp_rb ▸ hsp16
  have hpure : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx2]; exact hdst_bnd
  have hpre : (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) ⊢
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ memsetUninitSpec.pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Q)) := by
    refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memsetUninitSpec]
    rw [hsp_rb, hx0, hx2]
    sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 memsetUninitSpec_frameX30 (ctx_kyberKeyGenNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp_al (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memsetUninitSpec]
  rw [hsp_rb, hx0, hx1, hx2]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q))
    (by sep_frame) ?_
  exact Reaches.pure_left fun _ => hcont rb' (kgKeep_of_cs hkeep hcs)

private theorem step_kg_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst src : BitVec 64} {len : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb)
    (hx0 : rb.x0 = dst)
    (hx1 : rb.x1 = src)
    (hx2 : rb.x2.toNat = len)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off = some r := by rfl)
    (htgt : r.target = .sym "memcpy" false := by rfl)
    (hkind : r.kind = .call26 := by rfl)
    (hadd : r.addend = 0 := by rfl)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel)
    (hnext : off + 4 = nextOff := by rfl)
    (hcont : ∀ rb' : MachineRegs, KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.callTarget kyberKeyGenNeonAtom.id off r.target)
      (KyberKeyGenLoadedCtx pl) (memcpyUninitSpec dq srcBs) := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven, htgt]
    exact kgCtx_memcpy_uninit_ok hpl dq srcBs
  have hsp_rb : rb.sp = sp := hkeep.1
  have hsp_al : rb.sp.toNat % 16 = 0 := hsp_rb ▸ hsp16
  have hpure : srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by
    rw [hx0, hx1, hx2]; exact ⟨hlen, hdst_bnd, hsrc_bnd⟩
  have hpre : (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) ⊢
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (memcpyUninitSpec dq srcBs).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Q)) := by
    refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memcpyUninitSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    sep_frame
  refine Reaches.mono_pre hpre ?_
  refine step_atom_call26_frameX30 (memcpyUninitSpec_frameX30 dq srcBs) (ctx_kyberKeyGenNeon pl)
    hrel hkind hadd (by rw [htgt]; rfl) hw (by decide) hsp_al (Nat.zero_le _) hok ?_
  intro rb' hcs
  rw [add_off_bv64 _ off 4 nextOff hnext]
  dsimp only [memcpyUninitSpec]
  rw [hsp_rb, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q))
    (by sep_frame) ?_
  exact Reaches.pure_left fun _ => hcont rb' (kgKeep_of_cs hkeep hcs)

/-! ## 2. Shared 384-Byte Zero-Init & Both 16-Iter `serialize_12` Inner Loops -/

private theorem truncate16_zext128 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem readReg64_gpr8 (r : MachineRegs) : r.readReg64 (.gpr 8#5) = r.x8 := rfl
private theorem readReg64_gpr20 (r : MachineRegs) : r.readReg64 (.gpr 20#5) = r.x20 := rfl

private theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 0x20#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]

private theorem bv_mul24_succ (c : Nat) :
    BitVec.ofNat 64 (24 * c) + 0x18#64 = BitVec.ofNat 64 (24 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 24 * c + 24 = 24 * (c + 1) by omega]

private theorem srcCur_0x10_advance (src srcCur : BitVec 64) (c : Nat)
    (hsrc : srcCur = src + BitVec.ofNat 64 (32 * c)) :
    (srcCur + 0x10#64) + 0x20#64 =
      src + BitVec.ofNat 64 (32 * (c + 1)) + 0x10#64 := by
  rw [hsrc, BitVec.add_assoc (src + _),
      show (0x10#64 : BitVec 64) + 0x20#64 = 0x20#64 + 0x10#64 from rfl,
      ← BitVec.add_assoc (src + _), BitVec.add_assoc src, bv_mul32_succ]

private theorem finish_ser12_iter {onExit : ProcessOutcome → Prop}
    {pc srcCur dstCur : BitVec 64} {dq : Dfrac} {sub : CodeAtom} {pl' : LinkPlacement}
    {r : MachineRegs} {w0 w6 w12 w18 : BitVec 32} {h4 h10 h16 h22 : BitVec 16}
    {v0 v1 : BitVec 128} {P R' : SepProp} {post : BitVec 64 → SepProp}
    (hbs : leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
        leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22 =
      ser12PairBytes v0 v1)
    (hcont : Reaches onExit pc
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗
       ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
       ptsTo dstCur .full (ser12PairBytes v0 v1) ∗ R') post)
    (hperm : P ⊢
      (ptsTo dstCur .full (leBytes32 w0) ∗ ptsTo (dstCur + 4#64) .full (leBytes16 h4) ∗
       ptsTo (dstCur + 6#64) .full (leBytes32 w6) ∗ ptsTo (dstCur + 10#64) .full (leBytes16 h10) ∗
       ptsTo (dstCur + 12#64) .full (leBytes32 w12) ∗ ptsTo (dstCur + 16#64) .full (leBytes16 h16) ∗
       ptsTo (dstCur + 18#64) .full (leBytes32 w18) ∗ ptsTo (dstCur + 22#64) .full (leBytes16 h22)) ∗
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗
       ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗ R') := by
      sep_frame) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  rw [merge_ptsTo24_ser12 dstCur, hbs]
  exact Reaches.mono_pre (by sep_perm) hcont

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 List.replicate

/-- Shared 27-instruction `384`-byte zero-init sub-atom (`+0x6e94..+0x6f00` and `+0x7030..+0x709c`). -/
private theorem step_kg_zero384 {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    {sp x19v x20v x21v x22v x23v x24v x25v x26v : BitVec 64}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hkeep : KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp x19v x20v x21v x22v x23v x24v x25v x26v rb' →
      rb'.x8 = 0#64 →
      rb'.x9 = x21v →
      rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr kgZeroSubAtom.id + 0x6c#64)
        (CodeAtomLoaded kgZeroSubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (sp + 0x950#64) .full (List.replicate 384 0#8) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgZeroSubAtom.id + 0#64)
      (CodeAtomLoaded kgZeroSubAtom pl' ∗ regsOwn rb0 ∗
       ptsToUninit (sp + 0x950#64) 0x180 ∗ R) post := by
  rw [ptsToUninit_384_eq_slots24 (sp + 0x950#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rcases hkeep with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rb0; rename_i simd0; cases simd0
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 hv5 ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26 hv5
  kp_sub_steps to 0x6c
  refine FromSeedSubBase.bind_regs fun rb' hrb' => ?_
  refine Reaches.mono_pre ?_
    (hcont rb' (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  rw [← slots24_zero_eq_ptsTo_384 (sp + 0x950#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

/-- Inner 16-iter `serialize_12` loop 1 (`+0x6f00..+0x6f98`, dest base in `x23`). -/
private theorem step_kgSer1_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement}
    {sp src dst x19v x20v x21v x22v x24v x25v x26v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp x19v x20v x21v x22v dst x24v x25v x26v rb0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = src + 0x10#64)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp x19v x20v x21v x22v dst x24v x25v x26v rb' →
      Reaches onExit (pl'.atomAddr kgSer1SubAtom.id + 0x98#64)
        (CodeAtomLoaded kgSer1SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgSer1SubAtom.id + 0#64)
      (CodeAtomLoaded kgSer1SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => KgKeep sp x19v x20v x21v x22v dst x24v x25v x26v rb ∧
      rb.x8 = BitVec.ofNat 64 (24 * c) ∧
      rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.simd.v5 = dup8x16 0x0d01#16)
    (KgKeep sp x19v x20v x21v x22v dst x24v x25v x26v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx8, by simpa using hx9, hv5⟩ hcont
  intro c hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩, hx8c, hx9c, hv5c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx9c
  have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c
  ntt768_step
  ntt768_step
  rw [hptr_out]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals
  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := kgSer1SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          bv_mul24_succ c, srcCur_0x10_advance src srcCur c hsrc, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := kgSer1SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Inner 16-iter `serialize_12` loop 2 (`+0x709c..+0x7134`, dest base in `x22`). -/
private theorem step_kgSer2_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement}
    {sp src dst x19v x20v x21v x23v x24v x25v x26v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp x19v x20v x21v dst x23v x24v x25v x26v rb0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = src + 0x10#64)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp x19v x20v x21v dst x23v x24v x25v x26v rb' →
      Reaches onExit (pl'.atomAddr kgSer2SubAtom.id + 0x98#64)
        (CodeAtomLoaded kgSer2SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgSer2SubAtom.id + 0#64)
      (CodeAtomLoaded kgSer2SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => KgKeep sp x19v x20v x21v dst x23v x24v x25v x26v rb ∧
      rb.x8 = BitVec.ofNat 64 (24 * c) ∧
      rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.simd.v5 = dup8x16 0x0d01#16)
    (KgKeep sp x19v x20v x21v dst x23v x24v x25v x26v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx8, by simpa using hx9, hv5⟩ hcont
  intro c hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩, hx8c, hx9c, hv5c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx9c
  have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26 hx8c hx9c hv5c
  ntt768_step
  ntt768_step
  rw [hptr_out]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals
  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := kgSer2SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          bv_mul24_succ c, srcCur_0x10_advance src srcCur c hsrc, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := kgSer2SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Rolled 4-Iteration Outer Loops (`tHat` at `+0x6e94..+0x6fdc`, `sHat` at `+0x7030..+0x7178`) -/

private theorem kg_sp_add2_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (base off len : Nat) (h : base + off + len ≤ 0x6400 ∧ 0 < len) :
    (sp + BitVec.ofNat 64 base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, kg_sp_add_toNat hbnd (by omega)]; omega

private theorem bv_mul_0x180 (i : Nat) :
    BitVec.ofNat 64 i * 0x180#64 = BitVec.ofNat 64 (384 * i) := by
  rw [show (0x180#64 : BitVec 64) = BitVec.ofNat 64 384 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem bv_mul512_succ (i : Nat) :
    BitVec.ofNat 64 (0x200 * i) + 0x200#64 = BitVec.ofNat 64 (0x200 * (i + 1)) := by
  rw [← BitVec.ofNat_add, show 0x200 * i + 0x200 = 0x200 * (i + 1) by omega]

private theorem bv_succ_64 (i : Nat) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [← BitVec.ofNat_add]

private theorem x22_loop1_advance (i : Nat) :
    (0x2000#64 + BitVec.ofNat 64 (0x200 * i)) + 0x200#64 =
      0x2000#64 + BitVec.ofNat 64 (0x200 * (i + 1)) := by
  rw [BitVec.add_assoc, bv_mul512_succ]

private theorem with_kg_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb : MachineRegs, rb = r → Reaches onExit pc (A ∗ regsOwn rb ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post :=
  h r rfl

private theorem range4_map_flatten (f : Nat → List (BitVec 8)) :
    ((List.range 4).map f).flatten = f 0 ++ (f 1 ++ (f 2 ++ f 3)) := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide]; simp

private theorem merge_4x384 (base : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8))
    (h0 : b0.length = 384) (h1 : b1.length = 384) (h2 : b2.length = 384) (h3 : b3.length = 384) :
    (ptsTo base .full b0 ∗ ptsTo (base + 0x180#64) .full b1 ∗
     ptsTo (base + 0x300#64) .full b2 ∗ ptsTo (base + 0x480#64) .full b3) =
    ptsTo base .full (b0 ++ (b1 ++ (b2 ++ b3))) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0,
      ptsTo_append (by simp [h1, h2, h3]), h1,
      ptsTo_append (by simp [h2, h3]), h2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- Single iteration `i : Fin 4` of outer loop 1 (`tHat[i]`, `+0x6e94 → +0x6e94` / `+0x6fdc`). -/
private theorem step_kg_outer1_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x26v : BitVec 64} {cap : Nat}
    (i : Fin 4) {p16 : Poly16} {f : Poly}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hb : PolyBounded16 1664 p16) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * i.val))
      (sp + 0x950#64) 0x180#64 0x2800#64 x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 (i.val + 1))
        (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)) + 0x10#64)
        (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
        (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rb' →
      rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit
        (pl.atomAddr kyberKeyGenNeonAtom.id + (if i.val < 3 then 0x6e94#64 else 0x6fdc#64))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsToUninit (sp + 0x950#64) 0x180 ∗
         ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
           (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) .full (byteEncode 12 f) ∗
         ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e94#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsToUninit (sp + 0x950#64) 0x180 ∗
       ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
         (poly32Bytes (PolyVec128 p16)) ∗
       ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post := by
  -- 1. Zero 384-byte scratch buffer (`+0x6e94 .. +0x6f00`):
  refine reaches_enter_kg_subAtom (start := 0x6e94) (len := 0x6c)
    kgZeroSubAtom rfl kgZeroBytes_eq fun plZ hlinkZ => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_zero384 (pl' := plZ) hsp16 hkeep hv5 fun rbZ hkZ hx8Z hx9Z hv5Z => ?_)
  refine reaches_exit_kg_subAtom kgZeroSubAtom rfl hlinkZ (endOff := 0x6f00)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (List.replicate 384 0#8) ∗
      ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 2. Inner 16-iter `serialize_12` loop (`+0x6f00 .. +0x6f98`):
  refine reaches_enter_kg_subAtom (start := 0x6f00) (len := 0x98)
    kgSer1SubAtom rfl kgSer1Bytes_eq fun plS hlinkS => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kgSer1_loop (pl' := plS) (src := sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val))
      (dst := sp + 0x950#64) hb (by decide) hr hcanon hkZ hx8Z hx9Z hv5Z fun rbS hkS => ?_)
  refine reaches_exit_kg_subAtom kgSer1SubAtom rfl hlinkS (endOff := 0x6f98)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 3. Pre-memcpy1 setup (`+0x6f98 .. +0x6fb0`):
  refine reaches_enter_kg_subAtom (start := 0x6f98) (len := 0x18)
    kgMid1aSubAtom rfl kgMid1aBytes_eq fun plM1a hlinkM1a => ?_
  rcases hkS with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbS; rename_i simdS; cases simdS
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x18
  refine with_kg_regs fun rbM1a hrbM1a => ?_
  refine reaches_exit_kg_subAtom kgMid1aSubAtom rfl hlinkM1a (endOff := 0x6fb0)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 4. Call `memcpy(sp + 0x5bd0, sp + 0x950, 384)` at `+0x6fb0`:
  have hkM1a : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rbM1a := by
    subst hrbM1a
    exact ⟨rfl, rfl, rfl, rfl, rfl, x22_loop1_advance i.val, rfl, rfl, rfl, bv_succ_64 i.val⟩
  refine step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
    (dst := sp + 0x5bd0#64) (src := sp + 0x950#64) (len := 384)
    (hpl.veneerAt_none (off := 0x6fb0)) hsp16 (byteEncode12_len f)
    (kg_sp_off_len_bound hsp_bnd 0x5bd0 384) (kg_sp_off_len_bound hsp_bnd 0x950 384)
    hkM1a
    (by subst hrbM1a; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbM1a; rfl)
    (by subst hrbM1a; rfl) (hw := kg_bl_6fb0_w)
    (hcont := fun rbC1 hkC1 => ?_)
  -- 5. Pre-memcpy2 setup (`+0x6fb4 .. +0x6fc4`, `madd`):
  refine reaches_enter_kg_subAtom (start := 0x6fb4) (len := 0x10)
    kgMid1bSubAtom rfl kgMid1bBytes_eq fun plM1b hlinkM1b => ?_
  rcases hkC1 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC1; rename_i simdC1; cases simdC1
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x10
  refine with_kg_regs fun rbM1b hrbM1b => ?_
  refine reaches_exit_kg_subAtom kgMid1bSubAtom rfl hlinkM1b (endOff := 0x6fc4)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsTo (sp + 0x5bd0#64) .full (byteEncode 12 f) ∗ R) rfl ?_ (by sep_perm)
  -- 6. Call `memcpy(sp + 0x5250 + 384 * i, sp + 0x5bd0, 384)` at `+0x6fc4`:
  have hkM1b : KgKeep sp (sp + 0x5250#64) (BitVec.ofNat 64 i.val)
      (sp + 0x49d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (0x2000#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x950#64) 0x180#64 0x2800#64 (BitVec.ofNat 64 (i.val + 1)) rbM1b := by
    subst hrbM1b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
    (dst := sp + 0x5250#64 + BitVec.ofNat 64 (384 * i.val)) (src := sp + 0x5bd0#64) (len := 384)
    (hpl.veneerAt_none (off := 0x6fc4)) hsp16 (byteEncode12_len f)
    (kg_sp_add2_bound hsp_bnd 0x5250 (384 * i.val) 384 (by omega))
    (kg_sp_off_len_bound hsp_bnd 0x5bd0 384)
    hkM1b
    (by subst hrbM1b; simp only [bv_mul_0x180])
    (by subst hrbM1b; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbM1b; rfl) (hw := kg_bl_6fc4_w)
    (hcont := fun rbC2 hkC2 => ?_)
  -- 7. Release staging buffers `[sp+0x950..+0x180)` and `[sp+0x5bd0..+0x180)`:
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x950#64) ?_
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x5bd0#64) ?_
  -- 8. Loop tail (`+0x6fc8 .. +0x6fdc`, reload `q5`, `cmp`, `b.ne`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6fc8) (len := 0x14)
      kgTail1SubAtom rfl kgTail1Bytes_eq fun plT hlinkT => ?_)
  rcases hkC2 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC2; rename_i simdC2; cases simdC2
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25 h26
  kp_sub_steps to 0x10
  rcases i with ⟨iv, hiv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl | rfl
  · sym_branch
    rw [subLink_pc_sub kgTail1SubAtom hlinkT (target := 0x6e94#64) (by decide +kernel)]
    refine with_kg_regs fun rbT hrbT => ?_
    exact Reaches.mono_pre (by sep_frame)
      (hcont rbT
        (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
          by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrbT; dsimp only; decide))
  · sym_branch
    rw [subLink_pc_sub kgTail1SubAtom hlinkT (target := 0x6e94#64) (by decide +kernel)]
    refine with_kg_regs fun rbT hrbT => ?_
    exact Reaches.mono_pre (by sep_frame)
      (hcont rbT
        (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
          by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrbT; dsimp only; decide))
  · sym_branch
    rw [subLink_pc_sub kgTail1SubAtom hlinkT (target := 0x6e94#64) (by decide +kernel)]
    refine with_kg_regs fun rbT hrbT => ?_
    exact Reaches.mono_pre (by sep_frame)
      (hcont rbT
        (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
          by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrbT; dsimp only; decide))
  · sym_branch
    rw [SubLink.pc_step kgTail1SubAtom hlinkT (target := 0x6fdc#64) (by decide +kernel)]
    refine with_kg_regs fun rbT hrbT => ?_
    exact Reaches.mono_pre (by sep_frame)
      (hcont rbT
        (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
          by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrbT; dsimp only; decide))

/-- Single iteration `i : Fin 4` of outer loop 2 (`sHat[i]`, `+0x7030 → +0x7030` / `+0x7178`). -/
private theorem step_kg_outer2_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x25v x26v : BitVec 64} {cap : Nat}
    (i : Fin 4) {p16 : Poly16} {f : Poly}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hb : PolyBounded16 1664 p16) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * i.val))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) x25v x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
        (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * (i.val + 1)) + 0x10#64)
        (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 (i.val + 1))
        (BitVec.ofNat 64 (i.val + 1)) x26v rb' →
      rb'.simd.v5 = dup8x16 0x0d01#16 →
      Reaches onExit
        (pl.atomAddr kyberKeyGenNeonAtom.id + (if i.val < 3 then 0x7030#64 else 0x7178#64))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsToUninit (sp + 0x950#64) 0x180 ∗
         ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
           (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) .full (byteEncode 12 f) ∗
         ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7030#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsToUninit (sp + 0x950#64) 0x180 ∗
       ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
         (poly32Bytes (PolyVec128 p16)) ∗
       ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
       ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post := by
  -- 1. Zero 384-byte scratch buffer (reusing byte-identical `kgZeroSubAtom` at `+0x7030 .. +0x709c`):
  refine reaches_enter_kg_subAtom (start := 0x7030) (len := 0x6c)
    kgZeroSubAtom rfl kgZeroBytes_eq_loop2 fun plZ hlinkZ => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_zero384 (pl' := plZ) hsp16 hkeep hv5 fun rbZ hkZ hx8Z hx9Z hv5Z => ?_)
  refine reaches_exit_kg_subAtom kgZeroSubAtom rfl hlinkZ (endOff := 0x709c)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (List.replicate 384 0#8) ∗
      ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 2. Inner 16-iter `serialize_12` loop 2 (`+0x709c .. +0x7134`):
  refine reaches_enter_kg_subAtom (start := 0x709c) (len := 0x98)
    kgSer2SubAtom rfl kgSer2Bytes_eq fun plS hlinkS => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kgSer2_loop (pl' := plS) (src := sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val))
      (dst := sp + 0x950#64) hb (by decide) hr hcanon hkZ hx8Z hx9Z hv5Z fun rbS hkS => ?_)
  refine reaches_exit_kg_subAtom kgSer2SubAtom rfl hlinkS (endOff := 0x7134)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 3. Pre-memcpy1 setup (`+0x7134 .. +0x714c`):
  refine reaches_enter_kg_subAtom (start := 0x7134) (len := 0x18)
    kgMid2aSubAtom rfl kgMid2aBytes_eq fun plM2a hlinkM2a => ?_
  rcases hkS with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbS; rename_i simdS; cases simdS
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x18
  refine with_kg_regs fun rbM2a hrbM2a => ?_
  refine reaches_exit_kg_subAtom kgMid2aSubAtom rfl hlinkM2a (endOff := 0x714c)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) rfl ?_ (by sep_perm)
  -- 4. Call `memcpy(sp + 0x61d0, sp + 0x950, 384)` at `+0x714c`:
  have hkM2a : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) x26v rbM2a := by
    subst hrbM2a
    exact ⟨rfl, rfl, rfl, bv_mul512_succ i.val, rfl, rfl, rfl, rfl, bv_succ_64 i.val, rfl⟩
  refine step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
    (dst := sp + 0x61d0#64) (src := sp + 0x950#64) (len := 384)
    (hpl.veneerAt_none (off := 0x714c)) hsp16 (byteEncode12_len f)
    (kg_sp_off_len_bound hsp_bnd 0x61d0 384) (kg_sp_off_len_bound hsp_bnd 0x950 384)
    hkM2a
    (by subst hrbM2a; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbM2a; rfl)
    (by subst hrbM2a; rfl) (hw := kg_bl_714c_w)
    (hcont := fun rbC1 hkC1 => ?_)
  -- 5. Pre-memcpy2 setup (`+0x7150 .. +0x7160`, `madd`):
  refine reaches_enter_kg_subAtom (start := 0x7150) (len := 0x10)
    kgMid2bSubAtom rfl kgMid2bBytes_eq fun plM2b hlinkM2b => ?_
  rcases hkC1 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC1; rename_i simdC1; cases simdC1
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x10
  refine with_kg_regs fun rbM2b hrbM2b => ?_
  refine reaches_exit_kg_subAtom kgMid2bSubAtom rfl hlinkM2b (endOff := 0x7160)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsTo (sp + 0x950#64) .full (byteEncode 12 f) ∗
      ptsTo (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val)) .full
        (poly32Bytes (PolyVec128 p16)) ∗
      ptsToUninit (sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) 0x180 ∗
      ptsTo (sp + 0x61d0#64) .full (byteEncode 12 f) ∗ R) rfl ?_ (by sep_perm)
  -- 6. Call `memcpy(sp + 0x5bd0 + 384 * i, sp + 0x61d0, 384)` at `+0x7160`:
  have hkM2b : KgKeep sp (sp + 0x5bd0#64) (BitVec.ofNat 64 (0x200 * (i.val + 1)))
      (sp + 0x21d0#64 + BitVec.ofNat 64 (0x200 * i.val) + 0x10#64)
      (sp + 0x950#64) 0x180#64 (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) x26v rbM2b := by
    subst hrbM2b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine step_kg_memcpy_uninit hpl .full (byteEncode 12 f)
    (dst := sp + 0x5bd0#64 + BitVec.ofNat 64 (384 * i.val)) (src := sp + 0x61d0#64) (len := 384)
    (hpl.veneerAt_none (off := 0x7160)) hsp16 (byteEncode12_len f)
    (kg_sp_add2_bound hsp_bnd 0x5bd0 (384 * i.val) 384 (by omega))
    (kg_sp_off_len_bound hsp_bnd 0x61d0 384)
    hkM2b
    (by subst hrbM2b; simp only [bv_mul_0x180])
    (by subst hrbM2b; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbM2b; rfl) (hw := kg_bl_7160_w)
    (hcont := fun rbC2 hkC2 => ?_)
  -- 7. Release staging buffers `[sp+0x950..+0x180)` and `[sp+0x61d0..+0x180)`:
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x950#64) ?_
  refine reaches_forget_at (byteEncode12_len f) (addr := sp + 0x61d0#64) ?_
  -- 8. Loop tail (`+0x7164 .. +0x7178`, reload `q5`, `cmp`, `b.ne`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x7164) (len := 0x14)
      kgTail2SubAtom rfl kgTail2Bytes_eq fun plT hlinkT => ?_)
  rcases hkC2 with ⟨hsp, hfp, h19, h20, h21, h22, h23, h24, h25, h26⟩
  cases rbC2; rename_i simdC2; cases simdC2
  dsimp only at hsp hfp h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  cases hsp.symm; cases h26.symm
  subst hfp h19 h20 h21 h22 h23 h24 h25
  kp_sub_steps to 0x10
  rcases i with ⟨iv, hiv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl | rfl
  · sym_branch hbr
    · rw [subLink_pc_sub kgTail2SubAtom hlinkT (target := 0x7030#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => ?_
      exact Reaches.mono_pre (by sep_frame)
        (hcont rbT
          (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
            by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide))
    · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide)
  · sym_branch hbr
    · rw [subLink_pc_sub kgTail2SubAtom hlinkT (target := 0x7030#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => ?_
      exact Reaches.mono_pre (by sep_frame)
        (hcont rbT
          (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
            by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide))
    · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide)
  · sym_branch hbr
    · rw [subLink_pc_sub kgTail2SubAtom hlinkT (target := 0x7030#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => ?_
      exact Reaches.mono_pre (by sep_frame)
        (hcont rbT
          (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
            by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide))
    · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide)
  · sym_branch hbr
    · exfalso; simp only [readReg64_gpr20] at hbr; exact absurd hbr (by decide)
    · rw [SubLink.pc_step kgTail2SubAtom hlinkT (target := 0x7178#64) (by decide +kernel)]
      refine with_kg_regs fun rbT hrbT => ?_
      exact Reaches.mono_pre (by sep_frame)
        (hcont rbT
          (by subst hrbT; exact ⟨rfl, rfl, rfl, rfl,
            by simp only [bv64_add_eq, BitVec.add_assoc]; congr 1, rfl, rfl, rfl, rfl, rfl⟩)
          (by subst hrbT; dsimp only; decide))

/-! ## 4. Full 4-Iteration Loops & End-to-End `kg_trackD_encode_core` (`+0x6e3c .. +0x7178`) -/

private theorem split_uninit_4x384 (base : BitVec 64) :
    ptsToUninit base 0x600 =
      (ptsToUninit base 0x180 ∗ ptsToUninit (base + 0x180#64) 0x180 ∗
       ptsToUninit (base + 0x300#64) 0x180 ∗ ptsToUninit (base + 0x480#64) 0x180) := by
  rw [show (0x600 : Nat) = 0x180 + (0x180 + (0x180 + 0x180)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem step_kg_loop1_all {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x26v : BitVec 64} {cap : Nat}
    {tHat16 : Fin 4 → Poly16} {tHat : Array Poly}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (htHat : Vec4Represents 1664 tHat16 tHat)
    (htHat_lt : ∀ i : Fin 4, ∀ idx < 256, (tHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5250#64) 0#64 (sp + 0x49d0#64 + 0x10#64) 0x2000#64
      (sp + 0x950#64) 0x180#64 0x2800#64 x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x29 = sp + 0x63a0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6fdc#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsToUninit (sp + 0x950#64) 0x180 ∗
         polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
         ptsTo (sp + 0x5250#64) .full
           (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten) ∗
         ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e94#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsToUninit (sp + 0x950#64) 0x180 ∗
       polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
       ptsToUninit (sp + 0x5250#64) 0x600 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x180 ∗ R) post := by
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  unfold polyVec4Sep
  rw [split_uninit_4x384 (sp + 0x5250#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Iter 0
  refine Reaches.mono_pre
    (by simp only [h0, Nat.mul_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_kg_outer1_iter hpl 0 hsp16 hsp_bnd (htHat 0).1 (htHat 0).2 (htHat_lt 0)
      (by simpa only [h0, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hkeep)
      hv5 fun rb1 hk1 hv5_1 => ?_)
  dsimp only [Fin.val_zero, show (0 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 1
  refine Reaches.mono_pre
    (by simp only [h1, Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer1_iter hpl 1 hsp16 hsp_bnd (htHat 1).1 (htHat 1).2 (htHat_lt 1)
      hk1 hv5_1 fun rb2 hk2 hv5_2 => ?_)
  dsimp only [Fin.val_one, show (1 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 2
  refine Reaches.mono_pre
    (by simp only [h2, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer1_iter hpl 2 hsp16 hsp_bnd (htHat 2).1 (htHat 2).2 (htHat_lt 2)
      hk2 hv5_2 fun rb3 hk3 hv5_3 => ?_)
  dsimp only [Fin.val_two, show (2 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 3
  refine Reaches.mono_pre
    (by simp only [h3, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer1_iter hpl 3 hsp16 hsp_bnd (htHat 3).1 (htHat 3).2 (htHat_lt 3)
      hk3 hv5_3 fun rb4 hk4 _ => ?_)
  simp only [h3, show ¬ (3 < 3) by decide, ↓reduceIte]
  have hgoal := hcont rb4 hk4.1 hk4.2.1
  rw [range4_map_flatten, ← merge_4x384 (sp + 0x5250#64) _ _ _ _
      (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _)] at hgoal
  unfold polyVec4Sep at hgoal
  simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at hgoal ⊢
  exact Reaches.mono_pre (by sep_perm) hgoal

private theorem step_kg_loop2_all {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {sp x25v x26v : BitVec 64} {cap : Nat}
    {sHat16 : Fin 4 → Poly16} {sHat : Array Poly}
    {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hsHat : Vec4Represents 1664 sHat16 sHat)
    (hsHat_lt : ∀ i : Fin 4, ∀ idx < 256, (sHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (hkeep : KgKeep sp (sp + 0x5bd0#64) 0#64 (sp + 0x21d0#64 + 0x10#64)
      (sp + 0x950#64) 0x180#64 0#64 x25v x26v rb0)
    (hv5 : rb0.simd.v5 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x29 = sp + 0x63a0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7178#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsToUninit (sp + 0x950#64) 0x180 ∗
         polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
         ptsTo (sp + 0x5bd0#64) .full
           (((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten) ∗
         ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7030#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb0 ∗ KyberKeyGenLoadedCtx pl ∗
       StackBelow sp cap ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
       ptsToUninit (sp + 0x950#64) 0x180 ∗
       polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
       ptsToUninit (sp + 0x5bd0#64) 0x600 ∗
       ptsToUninit (sp + 0x61d0#64) 0x180 ∗ R) post := by
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  unfold polyVec4Sep
  rw [split_uninit_4x384 (sp + 0x5bd0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Iter 0
  refine Reaches.mono_pre
    (by simp only [h0, Nat.mul_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (step_kg_outer2_iter hpl 0 hsp16 hsp_bnd (hsHat 0).1 (hsHat 0).2 (hsHat_lt 0)
      (by simpa only [h0, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hkeep)
      hv5 fun rb1 hk1 hv5_1 => ?_)
  dsimp only [Fin.val_zero, show (0 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 1
  refine Reaches.mono_pre
    (by simp only [h1, Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer2_iter hpl 1 hsp16 hsp_bnd (hsHat 1).1 (hsHat 1).2 (hsHat_lt 1)
      hk1 hv5_1 fun rb2 hk2 hv5_2 => ?_)
  dsimp only [Fin.val_one, show (1 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 2
  refine Reaches.mono_pre
    (by simp only [h2, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer2_iter hpl 2 hsp16 hsp_bnd (hsHat 2).1 (hsHat 2).2 (hsHat_lt 2)
      hk2 hv5_2 fun rb3 hk3 hv5_3 => ?_)
  dsimp only [Fin.val_two, show (2 : Nat) < 3 by decide, ↓reduceIte]
  -- Iter 3
  refine Reaches.mono_pre
    (by simp only [h3, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (step_kg_outer2_iter hpl 3 hsp16 hsp_bnd (hsHat 3).1 (hsHat 3).2 (hsHat_lt 3)
      hk3 hv5_3 fun rb4 hk4 _ => ?_)
  simp only [h3, show ¬ (3 < 3) by decide, ↓reduceIte]
  have hgoal := hcont rb4 hk4.1 hk4.2.1
  rw [range4_map_flatten, ← merge_4x384 (sp + 0x5bd0#64) _ _ _ _
      (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _) (byteEncode12_len _)] at hgoal
  unfold polyVec4Sep at hgoal
  simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at hgoal ⊢
  exact Reaches.mono_pre (by sep_perm) hgoal

private theorem split_uninit_0040 (sp : BitVec 64) :
    ptsToUninit (sp + 0x0040#64) 0x2190 =
      (ptsToUninit (sp + 0x0040#64) 0x0900 ∗ ptsToUninit (sp + 0x0940#64) 16 ∗
       ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700) := by
  rw [show (0x2190 : Nat) = 0x0900 + (16 + (0x0180 + 0x1700)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_51d0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x51d0#64) 0x1190 =
      (ptsToUninit (sp + 0x51d0#64) 16 ∗ ptsToUninit (sp + 0x51e0#64) 16 ∗
       ptsToUninit (sp + 0x51f0#64) 0x0060 ∗ ptsToUninit (sp + 0x5250#64) 0x0600 ∗
       ptsToUninit (sp + 0x5850#64) 16 ∗ ptsToUninit (sp + 0x5860#64) 16 ∗
       ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗
       ptsToUninit (sp + 0x5d50#64) 0x0480 ∗ ptsToUninit (sp + 0x61d0#64) 0x0180 ∗
       ptsToUninit (sp + 0x6350#64) 0x0010) := by
  rw [show (0x1190 : Nat) = 16 + (16 + (0x0060 + (0x0600 + (16 + (16 + (0x0360 + (0x0180 + (0x0480 + (0x0180 + 0x0010))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_uninit_5bd0 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗ ptsToUninit (sp + 0x5d50#64) 0x0480) =
      ptsToUninit (sp + 0x5bd0#64) 0x0600 := by
  rw [show (0x0600 : Nat) = 0x0180 + 0x0480 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_uninit_61d0 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x61d0#64) 0x0180 ∗ ptsToUninit (sp + 0x6350#64) 0x0010) =
      ptsToUninit (sp + 0x61d0#64) 0x0190 := by
  rw [show (0x0190 : Nat) = 0x0180 + 0x0010 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_uninit_0040_to_5250 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x0040#64) 0x0900 ∗ ptsToUninit (sp + 0x0940#64) 16 ∗
     ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
     ptsToUninit (sp + 0x21d0#64) 0x0800 ∗ ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
     ptsToUninit (sp + 0x49d0#64) 0x0800 ∗ ptsToUninit (sp + 0x51d0#64) 16 ∗
     ptsToUninit (sp + 0x51e0#64) 16 ∗ ptsToUninit (sp + 0x51f0#64) 0x0060) =
      ptsToUninit (sp + 0x0040#64) 0x5210 := by
  rw [show (0x5210 : Nat) = 0x0900 + (16 + (0x0180 + (0x1700 + (0x0800 + (0x2000 + (0x0800 + (16 + (16 + 0x0060)))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_pk_bytes (base : BitVec 64) (tEnc : List (BitVec 8)) (v0 v1 : BitVec 128)
    (htLen : tEnc.length = 0x600) :
    (ptsTo base .full tEnc ∗
     ptsTo (base + 0x600#64) .full (leBytes128 v0) ∗
     ptsTo (base + 0x610#64) .full (leBytes128 v1)) =
      ptsTo base .full (tEnc ++ (leBytes128 v0 ++ leBytes128 v1)) := by
  rw [ptsTo_append (by simp [htLen]), htLen, ptsTo_append (by simp)]
  simp only [Carbon.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]

/-- Full `0-sorry` verification of `+0x6e3c .. +0x7178` under canonicality `< mlkemQ` of `sHat` and `tHat`. -/
private theorem kg_trackD_encode_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {remCap : Nat} {rho : List (BitVec 8)}
    {sHat tHat : Array Poly} {sHat16 tHat16 : Fin 4 → Poly16}
    {rb4 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrho : rho.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (_hrem : 1136 ≤ remCap)
    (hrb_sp : rb4.sp = sp) (hrb_fp : rb4.x29 = sp + 0x63a0#64)
    (hsHat : Vec4Represents 1664 sHat16 sHat)
    (htHat : Vec4Represents 1664 tHat16 tHat)
    (hsHat_lt : ∀ i : Fin 4, ∀ idx < 256, (sHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (htHat_lt : ∀ i : Fin 4, ∀ idx < 256, (tHat.getD i.val zeroPoly).getD idx 0 < mlkemQ)
    (hcont :
      let pk := ((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten ++ rho
      let skPke := ((List.range 4).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
      ∀ (rb5 : MachineRegs),
        rb5.sp = sp →
        rb5.x29 = sp + 0x63a0#64 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x7178#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb5 ∗ StackBelow sp remCap ∗
           kgHeaderSep sp seedPtr outPtr rho ∗
           ptsToUninit (sp + 0x0040#64) 0x5210 ∗
           ptsTo (sp + 0x5250#64) .full pk ∗
           ptsToUninit (sp + 0x5870#64) 0x0360 ∗
           ptsTo (sp + 0x5bd0#64) .full skPke ∗
           ptsToUninit (sp + 0x61d0#64) 0x0190 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6e3c#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb4 ∗ StackBelow sp remCap ∗
       kgHeaderSep sp seedPtr outPtr rho ∗
       ptsToUninit (sp + 0x0040#64) 0x2190 ∗
       polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
       ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
       polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
       ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post := by
  rcases bytes32_exists_pair hrho with ⟨vRho0, vRho1, hrho_eq⟩
  have hrho_take : rho.take 16 = leBytes128 vRho0 := by
    rw [hrho_eq, List.take_append_of_le_length (by rw [Carbon.length_leBytes128]),
      List.take_of_length_le (by rw [Carbon.length_leBytes128])]
  have hrho_drop : rho.drop 16 = leBytes128 vRho1 := by
    rw [hrho_eq, List.drop_append_of_le_length (by rw [Carbon.length_leBytes128]),
      List.drop_of_length_le (by rw [Carbon.length_leBytes128]), List.nil_append]
  refine reaches_with_kg_code ?_
  rw [split_uninit_0040 sp, split_uninit_51d0 sp]
  unfold kgHeaderSep
  rw [hrho_drop, hrho_take]
  -- 1. Unswap `rho` halves & setup `memset(sp + 0x5250, 0, 0x600)` (`+0x6e3c .. +0x6e60`):
  refine reaches_enter_kg_subAtom (start := 0x6e3c) (len := 0x24)
    kgPre1SubAtom rfl kgPre1Bytes_eq fun plP1 hlinkP1 => ?_
  cases rb4; rename_i simd4; cases simd4
  dsimp only at hrb_sp hrb_fp ⊢
  cases hrb_sp.symm; subst hrb_fp
  kp_sub_steps to 0x24
  refine with_kg_regs fun rbP1 hrbP1 => ?_
  refine reaches_exit_kg_subAtom kgPre1SubAtom rfl hlinkP1 (endOff := 0x6e60)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo sp .full (leBytes128 vRho1) ∗
      ptsTo (sp + 0x0010#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
      ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0900 ∗ ptsToUninit (sp + 0x0940#64) 16 ∗
      ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
      polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
      ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
      polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
      ptsTo (sp + 0x51d0#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x51e0#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x51f0#64) 0x0060 ∗ ptsToUninit (sp + 0x5250#64) 0x0600 ∗
      ptsToUninit (sp + 0x5850#64) 16 ∗ ptsToUninit (sp + 0x5860#64) 16 ∗
      ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗
      ptsToUninit (sp + 0x5d50#64) 0x0480 ∗ ptsToUninit (sp + 0x61d0#64) 0x0180 ∗
      ptsToUninit (sp + 0x6350#64) 0x0010 ∗ R) rfl ?_ (by sep_perm)
  -- 2. Call `memset(sp + 0x5250, 0, 0x600)` at `+0x6e60`:
  have hkP1 : KgKeep sp (sp + 0x5250#64) rbP1.x20 rbP1.x21 rbP1.x22 rbP1.x23 rbP1.x24 rbP1.x25 rbP1.x26 rbP1 := by
    subst hrbP1
    exact ⟨rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine step_kg_memset_uninit hpl (dst := sp + 0x5250#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x6e60)) hsp16 (kg_sp_off_len_bound hsp_bnd 0x5250 0x600)
    hkP1
    (by subst hrbP1; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbP1; rfl)
    (by subst hrbP1; rfl) (hw := kg_bl_6e60_w)
    (hcont := fun rbM1 hkM1 => ?_)
  refine reaches_forget_at replicate_0x600_len (addr := sp + 0x5250#64) ?_
  -- 3. Setup loop 1 registers & spill `q5` (`+0x6e64 .. +0x6e94`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6e64) (len := 0x30)
      kgInit1SubAtom rfl kgInit1Bytes_eq fun plI1 hlinkI1 => ?_)
  rcases hkM1 with ⟨hsp, hfp, h19, _, _, _, _, _, _, _⟩
  cases rbM1; rename_i simdM1; cases simdM1
  dsimp only at hsp hfp h19 ⊢
  cases hsp.symm; subst hfp h19
  kp_sub_steps to 0x30
  refine with_kg_regs fun rbI1 hrbI1 => ?_
  refine reaches_exit_kg_subAtom kgInit1SubAtom rfl hlinkI1 (endOff := 0x6e94)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo sp .full (leBytes128 vRho1) ∗
      ptsTo (sp + 0x0010#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
      ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0900 ∗
      ptsTo (sp + 0x0940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
      polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
      ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
      polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
      ptsTo (sp + 0x51d0#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x51e0#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x51f0#64) 0x0060 ∗ ptsToUninit (sp + 0x5250#64) 0x0600 ∗
      ptsToUninit (sp + 0x5850#64) 16 ∗ ptsToUninit (sp + 0x5860#64) 16 ∗
      ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0180 ∗
      ptsToUninit (sp + 0x5d50#64) 0x0480 ∗ ptsToUninit (sp + 0x61d0#64) 0x0180 ∗
      ptsToUninit (sp + 0x6350#64) 0x0010 ∗ R) rfl ?_ (by sep_perm)
  -- 4. Outer loop 1 (`4 × serialize_12` on `tHat`, `+0x6e94 .. +0x6fdc`):
  have hkI1 : KgKeep sp (sp + 0x5250#64) 0#64 (sp + 0x49d0#64 + 0x10#64) 0x2000#64
      (sp + 0x950#64) 0x180#64 0x2800#64 rbI1.x26 rbI1 := by
    subst hrbI1
    exact ⟨rfl, rfl, rfl, rfl,
      by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]; congr 1,
      rfl, rfl, rfl, rfl, rfl⟩
  have hv5I1 : rbI1.simd.v5 = dup8x16 0x0d01#16 := by subst hrbI1; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_loop1_all hpl hsp16 hsp_bnd htHat htHat_lt hkI1 hv5I1 fun rbL1 hspL1 hfpL1 => ?_)
  -- 5. Copy `rho` to `[sp+0x5850..sp+0x5870)` & setup `memset(sp + 0x5bd0, 0, 0x600)` (`+0x6fdc .. +0x7004`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x6fdc) (len := 0x28)
      kgPre2SubAtom rfl kgPre2Bytes_eq fun plP2 hlinkP2 => ?_)
  cases rbL1; rename_i simdL1; cases simdL1
  dsimp only at hspL1 hfpL1 ⊢
  cases hspL1.symm; subst hfpL1
  kp_sub_steps to 0x28
  refine with_kg_regs fun rbP2 hrbP2 => ?_
  refine reaches_exit_kg_subAtom kgPre2SubAtom rfl hlinkP2 (endOff := 0x7004)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo sp .full (leBytes128 vRho1) ∗
      ptsTo (sp + 0x0010#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
      ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0900 ∗
      ptsTo (sp + 0x0940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
      polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
      ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
      polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
      ptsTo (sp + 0x51d0#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x51e0#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x51f0#64) 0x0060 ∗
      ptsTo (sp + 0x5250#64) .full
        (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten) ∗
      ptsTo (sp + 0x5850#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x5860#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0600 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0180 ∗ ptsToUninit (sp + 0x6350#64) 0x0010 ∗ R) rfl ?_ ?_
  swap
  · rw [← merge_uninit_5bd0 sp]; sep_perm
  -- 6. Call `memset(sp + 0x5bd0, 0, 0x600)` at `+0x7004`:
  have hkP2 : KgKeep sp (sp + 0x5bd0#64) rbP2.x20 rbP2.x21 rbP2.x22 rbP2.x23 rbP2.x24 rbP2.x25 rbP2.x26 rbP2 := by
    subst hrbP2
    exact ⟨rfl, rfl, by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine step_kg_memset_uninit hpl (dst := sp + 0x5bd0#64) (len := 0x600)
    (hpl.veneerAt_none (off := 0x7004)) hsp16 (kg_sp_off_len_bound hsp_bnd 0x5bd0 0x600)
    hkP2
    (by subst hrbP2; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by subst hrbP2; rfl)
    (by subst hrbP2; rfl) (hw := kg_bl_7004_w)
    (hcont := fun rbM2 hkM2 => ?_)
  refine reaches_forget_at replicate_0x600_len (addr := sp + 0x5bd0#64) ?_
  -- 7. Setup loop 2 registers & spill `q5` (`+0x7008 .. +0x7030`):
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kg_subAtom (start := 0x7008) (len := 0x28)
      kgInit2SubAtom rfl kgInit2Bytes_eq fun plI2 hlinkI2 => ?_)
  rcases hkM2 with ⟨hsp, hfp, h19, _, _, _, _, _, _, _⟩
  cases rbM2; rename_i simdM2; cases simdM2
  dsimp only at hsp hfp h19 ⊢
  cases hsp.symm; subst hfp h19
  kp_sub_steps to 0x28
  refine with_kg_regs fun rbI2 hrbI2 => ?_
  refine reaches_exit_kg_subAtom kgInit2SubAtom rfl hlinkI2 (endOff := 0x7030)
    (P' := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo sp .full (leBytes128 vRho1) ∗
      ptsTo (sp + 0x0010#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x0020#64) .full (leBytes64 (sp + 0x51d0#64)) ∗
      ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
      ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
      ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x49d0#64)) ∗
      ptsToUninit (sp + 0x0040#64) 0x0900 ∗
      ptsTo (sp + 0x0940#64) .full (leBytes128 (dup8x16 0x0d01#16)) ∗
      ptsToUninit (sp + 0x0950#64) 0x0180 ∗ ptsToUninit (sp + 0x0ad0#64) 0x1700 ∗
      polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
      ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
      polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
      ptsTo (sp + 0x51d0#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x51e0#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x51f0#64) 0x0060 ∗
      ptsTo (sp + 0x5250#64) .full
        (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten) ∗
      ptsTo (sp + 0x5850#64) .full (leBytes128 vRho0) ∗
      ptsTo (sp + 0x5860#64) .full (leBytes128 vRho1) ∗
      ptsToUninit (sp + 0x5870#64) 0x0360 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0600 ∗
      ptsToUninit (sp + 0x61d0#64) 0x0180 ∗ ptsToUninit (sp + 0x6350#64) 0x0010 ∗ R) rfl ?_ (by sep_perm)
  -- 8. Outer loop 2 (`4 × serialize_12` on `sHat`, `+0x7030 .. +0x7178`):
  have hkI2 : KgKeep sp (sp + 0x5bd0#64) 0#64 (sp + 0x21d0#64 + 0x10#64)
      (sp + 0x950#64) 0x180#64 0#64 rbI2.x25 rbI2.x26 rbI2 := by
    subst hrbI2
    exact ⟨rfl, rfl, rfl, rfl,
      by simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd],
      rfl, rfl, rfl, rfl, rfl⟩
  have hv5I2 : rbI2.simd.v5 = dup8x16 0x0d01#16 := by subst hrbI2; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_kg_loop2_all hpl hsp16 hsp_bnd hsHat hsHat_lt hkI2 hv5I2 fun rb5 hsp5 hfp5 => ?_)
  -- 9. Release temporary slots, merge `pk` and uninit ranges, and invoke `hcont`:
  refine reaches_bupd_at (polyVec4Sep_to_uninit (sp + 0x21d0#64) sHat16) ?_
  refine reaches_bupd_at (polyVec4Sep_to_uninit (sp + 0x49d0#64) tHat16) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 (dup8x16 0x0d01#16)) (addr := sp + 0x0940#64) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 vRho0) (addr := sp + 0x51d0#64) ?_
  refine reaches_forget_at (Carbon.length_leBytes128 vRho1) (addr := sp + 0x51e0#64) ?_
  refine reaches_drop_kg_code (hcont rb5 hsp5 hfp5) ?_
  have htEncLen : (((List.range 4).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten).length = 0x600 := by
    rw [range4_map_flatten]; simp
  unfold kgHeaderSep
  rw [hrho_drop, hrho_take, hrho_eq,
      ← merge_pk_bytes (sp + 0x5250#64) _ vRho0 vRho1 htEncLen,
      ← merge_uninit_0040_to_5250 sp, ← merge_uninit_61d0 sp]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Discharges `TrackDEncodeSpec` (`+0x6e3c → +0x7178`). -/
theorem kg_trackD_encode_ok : TrackDEncodeSpec :=
  ⟨kg_trackD_encode_core⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenEncode
