/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.HmacV5LibcruxHmacDecomp
import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure
import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase
import LibsignalBinary.Proofs.Crypto.Sha2.HaclApi
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of `libcrux_hmac::hmac` (`Algorithm::Sha256`) (`Crypto.Hmac.LibcruxHmac`)

Proves `AbiCallOk` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` on the `Algorithm::Sha256` path
via ProofLib V5 (`ProofLib.Arm64.V5` Tier-0 `MidProg`) over
`GeneratedLean.VDec.HmacV5LibcruxHmacDecomp`, establishing equivalence to
`CryptoGames.HMAC.hmacWith sha256CompressState` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU64 ptsToUninit Entails
  ptsTo_append affine_elim sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId SymId CallConvId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg MidBlockCtx progArch wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  Arm64ProgLinked arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_sret_first
)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With hmacWith)
open VerifiedLibraries.MuslRust (memcpyAtom memcpySpec memcpy_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec
)
open LibsignalBinary.Generated.Crypto (
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  libcrux_hmac_cst16_off80Atom libcrux_hmac_cst16_off90Atom
  libcrux_hmac_cst16_off80AtomId libcrux_hmac_cst16_off90AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  sha256With_length hmacWith_length haclUpdateLastState
  libcruxHmacKeyBlock libcruxHmacKeyBlock_eq libcruxHmacKeyBlock_length
  libcruxHmacInnerPure libcruxHmacInnerPure_eq_sha256With libcruxHmacPure_eq_hmacWith
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  HaclSha256LoadedCtx bytes64_chunks4
  haclSha256InitSpec hacl_sha256_init_sym_ok
  haclSha256FinishSpec hacl_sha256_finish_sym_ok
  haclSha256FinishUninitSpec hacl_sha256_finish_uninit_sym_ok
  haclSha256UpdateNblocksSpec hacl_sha256_update_nblocks_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApi (
  haclSha256UpdateLastSpec hacl_sha256_update_last_sym_ok
  haclHash256Spec hacl_hash_256_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  libcruxHmacSym LibcruxHmacPlacement LibcruxHmacCtx
  EncodeTagOpt hmacTagOutLen hmacTagOutLen_le_32
  hmacPhysCost hmacSlotsCost hmacStackNeed freePhysRefund_64
  libcruxHmacSha256Spec libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx rust_alloc_zeroed_in_runtime_ctx
)
open GeneratedLean.VDec.HmacV5LibcruxHmacDecomp (
  hmacLibcruxHmac_cc hmacLibcruxHmac_ccTable hmacLibcruxHmac_hints
  hmacLibcruxHmac_l2 hmacLibcruxHmac_lowerSoundWith
)

/-! ## 1. Pure BitVec, SIMD `eor.16b`, & Memory Helpers -/

private theorem max_malloc_ge_64 : 64 ≤ MAX_MALLOC_REQ := by decide
private theorem max_malloc_ge_32 : 32 ≤ MAX_MALLOC_REQ := by decide

private theorem ptsTo_take_drop_eq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hk]

private theorem ptsTo_append4x16 (p : BitVec 64) (dq : Dfrac) {a b c d : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) (hd : d.length = 16) :
    ptsTo p dq (a ++ b ++ c ++ d) =
      (ptsTo p dq a ∗ ptsTo (p + 16#64) dq b ∗ ptsTo (p + 32#64) dq c ∗ ptsTo (p + 48#64) dq d) := by
  rw [ptsTo_append (by simp [ha, hb, hc, hd]), ptsTo_append (by simp [ha, hb, hc]), ptsTo_append (by simp [ha, hb])]
  simp only [List.length_append, ha, hb, hc]
  rw [show BitVec.ofNat 64 (16 + 16) = 32#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
      show BitVec.ofNat 64 (16 + 16 + 16) = 48#64 from rfl]; sep_perm

private theorem ptsTo64_eq_4x16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs.length = 64) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) dq (leBytes128 (word128OfBytesLE bs 48))) := by
  conv_lhs => rw [bytes64_chunks4 bs h]
  exact ptsTo_append4x16 p dq (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)

private theorem ptsTo32_eq_2x16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [h])]
  exact ptsTo_take_drop_eq p dq bs (k := 16) (by omega) (by omega)

private theorem ptsTo_rep64_split (p : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    ptsTo p .full (List.replicate 64 0#8) =
      (ptsTo p .full (List.replicate k 0#8) ∗
       ptsTo (p + BitVec.ofNat 64 k) .full (List.replicate (64 - k) 0#8)) := by
  conv_lhs => rw [show (64 : Nat) = k + (64 - k) by omega, List.replicate_add]
  rw [ptsTo_append (by simp; omega), List.length_replicate]

private theorem leBytes128_xor_rep16 (v c : BitVec 128) (b : BitVec 8)
    (hc : ∀ s : Fin 16, c.extractLsb' (8 * s.val) 8 = b) :
    leBytes128 (v ^^^ c) = (leBytes128 v).map (· ^^^ b) := by
  have he (off s : Nat) (hs : off = 0 ∨ off = 64) (h8 : s % 8 = 0) (hlt : s < 64) :
      ((v ^^^ c).extractLsb' off 64).extractLsb' s 8 =
        (v.extractLsb' off 64).extractLsb' s 8 ^^^ b := by
    rw [← hc ⟨(off + s) / 8, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show s + i < 64 by omega, show off + (s + i) = 8 * ((off + s) / 8) + i by omega]
  have h64 (off : Nat) (hs : off = 0 ∨ off = 64) :
      leBytes64 ((v ^^^ c).extractLsb' off 64) = (leBytes64 (v.extractLsb' off 64)).map (· ^^^ b) := by
    unfold leBytes64; simp only [List.map_cons, List.map_nil]
    rw [he off 0 hs (by omega) (by omega), he off 8 hs (by omega) (by omega),
        he off 16 hs (by omega) (by omega), he off 24 hs (by omega) (by omega),
        he off 32 hs (by omega) (by omega), he off 40 hs (by omega) (by omega),
        he off 48 hs (by omega) (by omega), he off 56 hs (by omega) (by omega)]
  unfold leBytes128; rw [List.map_append, h64 0 (.inl rfl), h64 64 (.inr rfl)]

private theorem ptsTo64_xor_pad (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 64)
    (c : BitVec 128) (b : BitVec 8) (hc : ∀ s : Fin 16, c.extractLsb' (8 * s.val) 8 = b) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0 ^^^ c)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16 ^^^ c)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32 ^^^ c)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48 ^^^ c))) =
    ptsTo p .full (bs.map (· ^^^ b)) := by
  simp only [leBytes128_xor_rep16 _ c b hc]
  have h16 (w : BitVec 128) : ((leBytes128 w).map (· ^^^ b)).length = 16 := by
    rw [List.length_map, AtomSep.Pure.leBytes128_length]
  conv_rhs => rw [bytes64_chunks4 bs h, List.map_append, List.map_append, List.map_append]
  exact (ptsTo_append4x16 p .full (h16 _) (h16 _) (h16 _) (h16 _)).symm

private theorem hmac_cst16_iv_ptsTo (p : BitVec 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0))) =
    ptsTo p .full (shaStateBytes sha256IV) := by
  have hiv : leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0) = shaStateBytes sha256IV := by
    decide +kernel
  rw [← hiv, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]

private theorem bv64_adrp_add_lo12 (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by bv_solve

private theorem roData_cst16 (atom : ObjDataAtom) (pl : LinkPlacement)
    (hr : atom.relocs = [] := by rfl) (hl : atom.bytes.length = atom.size := by decide)
    (h16 : atom.bytes.length = 16 := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 (word128OfBytesLE atom.bytes 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  exact roDataAtomLoaded_noRelocs hr hl

private theorem foldl_single_block (bs : List (BitVec 8)) (h : bs.length = 64) :
    (chunks64 (bs.take (64 * (64 / 64)))).foldl sha256CompressState sha256IV =
      sha256CompressState sha256IV bs := by
  rw [show 64 * (64 / 64) = 64 from rfl, List.take_of_length_le (by omega),
      chunks64_exact_one bs h, List.foldl_cons, List.foldl_nil]

private theorem bv_lsr32_of_lt32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 n >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem tagSel_val {tagOpt : Option (BitVec 64)} {x5 x6 : BitVec 64} (htag : EncodeTagOpt tagOpt x5 x6) :
    let tagCand := if (x5.truncate 32 &&& 1#32) != 0#32 then x6 else 32#64
    (if decide (tagCand.toNat < 32) then tagCand else 32#64) = BitVec.ofNat 64 (hmacTagOutLen tagOpt) := by
  dsimp only; cases tagOpt with
  | none => dsimp only [EncodeTagOpt, hmacTagOutLen] at htag ⊢; rw [htag]; rfl
  | some n =>
    rcases htag with ⟨hb, hx6⟩; rw [hx6, hb]; dsimp only [hmacTagOutLen, Nat.min_def]
    by_cases hlt : n.toNat < 32
    · simp [hlt, Nat.le_of_lt hlt]
    · by_cases heq : n.toNat = 32
      · have : n = 32#64 := BitVec.eq_of_toNat_eq heq; subst this; rfl
      · simp [hlt, show ¬(n.toNat ≤ 32) by omega]

private theorem hmac_nonempty_nblk_arith {L : Nat} (hpos : 0 < L) (hlt32 : L < 2 ^ 32) :
    let w8 : BitVec 32 := BitVec.ofNat 32 L
    let w12 : BitVec 32 := w8 >>> 6
    let w9 : BitVec 32 := w12 - 1#32
    let cond : Bool := decide (1 ≤ w12.toNat) && ((w8 &&& 0x3f#32) == 0#32)
    let w25 : BitVec 32 := (if cond then w9 else w12) <<< 6
    let w26 : BitVec 32 := if cond then w8 - (w9 <<< 6) else w8 &&& 0x3f#32
    let nblk : Nat := 64 * ((L - 1) / 64)
    w25 = BitVec.ofNat 32 nblk ∧ w26 = BitVec.ofNat 32 (L - nblk) ∧
    nblk < L ∧ 1 ≤ L - nblk ∧ L - nblk ≤ 64 := by
  dsimp only
  have hw8 : (BitVec.ofNat 32 L).toNat = L := Nat.mod_eq_of_lt hlt32
  have hlsr : (BitVec.ofNat 32 L >>> 6).toNat = L / 64 := by
    rw [BitVec.toNat_ushiftRight, hw8, Nat.shiftRight_eq_div_pow]
  have hand : (BitVec.ofNat 32 L &&& 0x3f#32).toNat = L % 64 := by
    rw [BitVec.toNat_and, hw8, show (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  by_cases hrem : L % 64 = 0
  · have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hand, hrem]; rfl))
    have hshl : (((BitVec.ofNat 32 L >>> 6) - 1#32) <<< 6).toNat = (L / 64 - 1) * 64 := by
      rw [BitVec.toNat_shiftLeft,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlsr, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega),
          hlsr, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hlsr, show 1 ≤ L / 64 by omega, decide_true, hmask, Bool.and_self, ↓reduceIte]
    refine ⟨BitVec.eq_of_toNat_eq (by rw [hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hw8, hshl]; omega),
            hw8, hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      by omega, by omega, by omega⟩
  · have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = false :=
      beq_eq_false_iff_ne.mpr fun heq => hrem (by simpa [hand] using congrArg BitVec.toNat heq)
    simp only [hmask, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_shiftLeft, hlsr, show L / 64 = (L - 1) / 64 by omega,
            Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]),
      BitVec.eq_of_toNat_eq (by
        rw [hand, show L - 64 * ((L - 1) / 64) = L % 64 by omega, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : L % 64 < 2 ^ 32)]),
      by omega, by omega, by omega⟩

/-! ## 2. ProofLib V5 External Environment, Linking, & Shared Context -/

private def regsWithGprs : List (BitVec 64) → MachineRegs
  | [] => {}
  | [x0] => { x0 }
  | [x0, x1] => { x0, x1 }
  | [x0, x1, x2] => { x0, x1, x2 }
  | [x0, x1, x2, x3] => { x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { x0, x1, x2, x3, x4 }
  | [x0, x1, x2, x3, x4, x5] => { x0, x1, x2, x3, x4, x5 }
  | _ => {}

private def regsWithSret7 (sret : BitVec 64) : List (BitVec 64) → MachineRegs
  | [x0, x1, x2, x3, x4, x5, x6] => { x8 := sret, x0, x1, x2, x3, x4, x5, x6 }
  | _ => { x8 := sret }

private def gprV4Spec (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => abi.pre (regsWithGprs xs))
    (fun xs rs => abi.post (regsWithGprs xs) (regsWithGprs rs))

private def hmacSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match s with
  | 99 => pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocZeroedSym
  | 2 => pl.symAddr "memcpy"
  | 4 => pl.symAddr rustAllocSym
  | 10 => pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256"
  | 11 => pl.atomAddr libcrux_hmac_cst16_off80AtomId
  | 12 => pl.atomAddr libcrux_hmac_cst16_off90AtomId
  | 13 => pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocks"
  | 23 => pl.symAddr rustDeallocSym
  | 24 => pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_last"
  | 25 => pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finish"
  | 26 => pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_init"
  | _ =>
    match hmacLibcruxHmac_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hmacLibcruxHmac_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
        match hmacLibcruxHmac_hints.syms.find? (fun d => d.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64

private def hmacStackOf (callocStack mallocStack freeStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => Nat.max 48 callocStack
  | 2 => 0
  | 4 => mallocStack
  | 10 => 480
  | 13 => 224
  | 23 => freeStack
  | 24 => 352
  | 25 => 16
  | 26 => 16
  | 99 => hmacStackNeed callocStack mallocStack freeStack
  | _ => 0

private def hmacMidFn : MidFn :=
  { cc := 0
    fn := hmacLibcruxHmac_l2
    abPred := FrameChunksAbLayout hmacLibcruxHmac_hints.frameSize hmacLibcruxHmac_hints.chunks }

private def hmacProg : MidProg :=
  MidProg.empty.add 99 hmacMidFn

private def hmacExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) : Arm64EnvCtx :=
  ((((((((((Arm64EnvCtx.empty (hmacSymAddr pl) hmacLibcruxHmac_ccTable
    |>.withCall 0 1 (gprV4Spec 1 0 0 rustNoAllocShimSpec))
    |>.withCall 1 2 (gprV4Spec 2 2 1 (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack))))
    |>.withCall 2 3 (gprV4Spec 3 3 1 (memcpySpec dqKey (List.replicate key.length 0#8) key)))
    |>.withCallFam 4 2 (fun ps : Nat × Nat => gprV4Spec 2 2 1 (rdlAllocSpec heap block ps.1 ps.2 mallocStack)))
    |>.withCallFam 10 4 (fun dst : BitVec 64 => gprV4Spec 4 5 0 (haclHash256Spec dst (List.replicate 32 0#8) keyPtr dqKey key)))
    |>.withCallFam 13 4 (fun x : Nat × BitVec 64 × Dfrac × List (BitVec 8) × BitVec 64 × ShaState =>
      gprV4Spec 4 5 0 (haclSha256UpdateNblocksSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)))
    |>.withCallFam 23 8 (fun x : BitVec 64 × Nat × Nat × Nat =>
      gprV4Spec 8 3 0 (freeBlockBudgetSpec heap block x.1 x.2.1 x.2.2.1 x.2.2.2 freeStack)))
    |>.withCallFam 24 9 (fun x : Nat × Nat × BitVec 64 × Dfrac × List (BitVec 8) × BitVec 64 × ShaState =>
      gprV4Spec 9 6 0 (haclSha256UpdateLastSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)))
    |>.withCallFam 25 6 (fun x : BitVec 64 × Dfrac × ShaState × BitVec 64 × List (BitVec 8) =>
      gprV4Spec 6 4 0 (haclSha256FinishSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)))
    |>.withCallFam 25 6 (fun x : BitVec 64 × Dfrac × ShaState × BitVec 64 =>
      gprV4Spec 6 4 0 (haclSha256FinishUninitSpec x.1 x.2.1 x.2.2.1 x.2.2.2)))
    |>.withCallFam 26 7 (fun x : BitVec 64 × List (BitVec 8) =>
      gprV4Spec 7 2 0 (haclSha256InitSpec x.1 x.2))

private theorem hmacStackOf_le (c m f : Nat) (s : SymId) (hs : s ≠ 99) :
    hmacStackOf c m f s ≤ Nat.max 480 (Nat.max (Nat.max 48 c) (Nat.max m f)) := by
  have h1 : 480 ≤ Nat.max 480 (Nat.max (Nat.max 48 c) (Nat.max m f)) := Nat.le_max_left _ _
  have h2 : Nat.max 48 c ≤ Nat.max 480 (Nat.max (Nat.max 48 c) (Nat.max m f)) :=
    le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : m ≤ Nat.max 480 (Nat.max (Nat.max 48 c) (Nat.max m f)) :=
    le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h4 : f ≤ Nat.max 480 (Nat.max (Nat.max 48 c) (Nat.max m f)) :=
    le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  unfold hmacStackOf
  split <;> first | exact absurd rfl hs | omega

private theorem hmacSymAddr_dataRefs (pl : LinkPlacement) :
    ∀ d ∈ hmacLibcruxHmac_hints.dataRefs,
      hmacSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  intro d hd
  simp only [hmacLibcruxHmac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp; rw [BitVec.add_zero];
     first | rfl | simp only [hmacSymAddr, LinkPlacement.resolveTarget_atom_zero])

private theorem hmacSymAddr_syms (pl : LinkPlacement) :
    ∀ d ∈ hmacLibcruxHmac_hints.syms,
      hmacSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  simp only [hmacLibcruxHmac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem hmacSymAddr_callees (pl : LinkPlacement) :
    ∀ d ∈ hmacLibcruxHmac_hints.callees,
      pl.isUndefWeakTarget d.target = false ∧ d.flavor = .sysv ∧
        hmacSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  simp only [hmacLibcruxHmac_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by
      dsimp
      first | rfl | simp only [hmacSymAddr, rustNoAllocShimSym, rustAllocZeroedSym,
        rustAllocSym, rustDeallocSym, LinkPlacement.resolveTarget_sym_zero]⟩

private theorem hmacExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    Arm64ExtSound onExit ctx
      (hmacExt pl heap block keyPtr dqKey key maxReq physAvail slotsAvail callocStack mallocStack freeStack)
      (hmacStackOf callocStack mallocStack freeStack) .sysv := by
  have hhacl : ctx ⊢ HaclSha256LoadedCtx pl := Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hcode_init : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_fin : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_nb : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  unfold hmacExt gprV4Spec
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hacl_sha256_init_sym_ok x.1 x.2 hpl.hacl.sym_sha256_init hcode_init)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hacl_sha256_finish_uninit_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2 hpl.hacl.sym_sha256_finish hcode_fin)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hacl_sha256_finish_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hpl.hacl.sym_sha256_finish hcode_fin)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hacl_sha256_update_last_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
      hpl.hacl hhacl hmemcpy_code hsym_memcpy)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hdealloc x.1 x.2.1 x.2.2.1 x.2.2.2)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun x => hacl_sha256_update_nblocks_sym_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      hpl.hacl.sym_sha256_update_nblocks hcode_nb hcode_upd hpl.hacl.ven_nblocks_update)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun dst => hacl_hash_256_sym_ok dst (List.replicate 32 0#8) keyPtr dqKey key
      hpl.hacl hhacl hmemcpy_code hsym_memcpy)
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_ rfl (fun _ => le_rfl)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ps => halloc ps.1 ps.2)
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl le_rfl
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hmemcpy_code (memcpy_sym_ok dqKey (List.replicate key.length 0#8) key hsym_memcpy))
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl le_rfl
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc_zeroed
  refine arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _) rfl le_rfl
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim

private theorem hmacProgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    Arm64ProgLinked onExit ctx hmacProg
      (hmacExt pl heap block keyPtr dqKey key maxReq physAvail slotsAvail callocStack mallocStack freeStack)
      (hmacStackOf callocStack mallocStack freeStack) .sysv := by
  have hExt := hmacExtSound heap block keyPtr dqKey key maxReq physAvail slotsAvail
    callocStack mallocStack freeStack hpl hhmac hmemcpy_code hsym_memcpy hshim halloc_zeroed halloc hdealloc
  refine (arm64ProgLinked_empty hExt).add rfl ?_
  intro envCtx hSymAddr _ hCc hEnvCalls
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hpl.no_veneer)
  let mcs := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
  refine hmacLibcruxHmac_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => hmacStackOf callocStack mallocStack freeStack d.sym)
    hcode hven ?_ ?_ ?_ ?_
  · intro d hd
    have hne : d.sym ≠ 99 := by
      have hall : hmacLibcruxHmac_hints.callees.all (fun x => x.sym != 99) = true := by decide +kernel
      exact bne_iff_ne.mp (List.all_eq_true.mp hall d hd)
    exact hmacStackOf_le callocStack mallocStack freeStack d.sym hne
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    obtain ⟨hweak, hflv, haddr⟩ := hmacSymAddr_callees pl desc hmem
    refine ⟨hweak, ?_⟩
    rw [← haddr]
    rw [hflv] at hsig
    exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hcall
  · intro d hd; rw [hSymAddr]; exact hmacSymAddr_syms pl d hd
  · intro d hd; rw [hSymAddr]; exact hmacSymAddr_dataRefs pl d hd

private structure PadPtrs where
  (k i o : BitVec 64)
  (hk : k ≠ 0#64) (hi : i ≠ 0#64) (ho : o ≠ 0#64)
  (hib : i.toNat + 64 ≤ 2 ^ 64) (hob : o.toNat + 64 ≤ 2 ^ 64)

/-- Bundled invariant parameters shared across the V5 block continuations. -/
private structure HmacCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr keyPtr dataPtr x5 x6 : BitVec 64)
  (dqKey dqData : Dfrac)
  (key data : List (BitVec 8))
  tagOpt : Option (BitVec 64)
  (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat)
  (hmax64 : 64 ≤ maxReq)
  (hphys : hmacPhysCost ≤ physAvail) (hslots : hmacSlotsCost ≤ slotsAvail)
  htag : EncodeTagOpt tagOpt x5 x6

namespace HmacCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private def ext (H : HmacCtx onExit pl) : Arm64EnvCtx :=
  hmacExt pl H.heap H.block H.keyPtr H.dqKey H.key H.maxReq H.physAvail H.slotsAvail
    H.callocStack H.mallocStack H.freeStack

private def abiPost (H : HmacCtx onExit pl) : SepProp :=
  (libcruxHmacSha256Spec H.heap H.block H.sretPtr H.keyPtr H.dqKey H.key H.dataPtr H.dqData H.data
    H.tagOpt H.physAvail H.slotsAvail H.callocStack H.mallocStack H.freeStack).post {} {}

private def finalPost (H : HmacCtx onExit pl) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic hmacLibcruxHmac_l2.allocas ab ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets (fun _ => H.abiPost))

private def blkCtx (H : HmacCtx onExit pl) (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := hmacProg
  ext := H.ext
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := hmacLibcruxHmac_l2
  ab := ab
  post := H.finalPost ab

private abbrev tagCand (H : HmacCtx onExit pl) : BitVec 64 :=
  if (H.x5.truncate 32 &&& 1#32) != 0#32 then H.x6 else 32#64

private abbrev k0 (H : HmacCtx onExit pl) : List (BitVec 8) :=
  libcruxHmacKeyBlock sha256CompressState H.key

private abbrev ipad (H : HmacCtx onExit pl) : List (BitVec 8) := H.k0.map (· ^^^ 0x36#8)
private abbrev opad (H : HmacCtx onExit pl) : List (BitVec 8) := H.k0.map (· ^^^ 0x5c#8)
private abbrev p3 (H : HmacCtx onExit pl) : Nat := H.physAvail - 3 * mallocPhysCost 64
private abbrev s3 (H : HmacCtx onExit pl) : Nat := H.slotsAvail - 3 * mallocSlotsCost 64

private theorem hk0_len (H : HmacCtx onExit pl) : H.k0.length = 64 :=
  libcruxHmacKeyBlock_length sha256CompressState H.key
private theorem hipad_len (H : HmacCtx onExit pl) : H.ipad.length = 64 := by
  rw [List.length_map, H.hk0_len]
private theorem hopad_len (H : HmacCtx onExit pl) : H.opad.length = 64 := by
  rw [List.length_map, H.hk0_len]

private abbrev PadBufs (H : HmacCtx onExit pl) (P : PadPtrs) (ipadBytes : List (BitVec 8)) : SepProp :=
  ptsTo P.k .full H.k0 ∗ H.block P.k 64 ∗
  ptsTo P.i .full ipadBytes ∗ H.block P.i 64 ∗
  ptsTo P.o .full H.opad ∗ H.block P.o 64 ∗
  ptsToUninit H.sretPtr 24

private theorem ab64_bnd {p : BitVec 64} (h : p.toNat + 128 ≤ 2 ^ 64) : (p + 64#64).toNat + 32 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ext_shim (H : HmacCtx onExit pl) :
    H.ext.calls 0 1 (gprV4Spec 1 0 0 rustNoAllocShimSpec) := by
  unfold ext hmacExt; simp [ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam, ProofLib.Arm64.V4.Arm64EnvCtx.withCall]

private theorem ext_alloc_zeroed (H : HmacCtx onExit pl) :
    H.ext.calls 1 2 (gprV4Spec 2 2 1 (rdlAllocZeroedSpec H.heap H.block H.maxReq H.physAvail H.slotsAvail (Nat.max 48 H.callocStack))) := by
  unfold ext hmacExt; simp [ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam, ProofLib.Arm64.V4.Arm64EnvCtx.withCall]

private theorem ext_memcpy (H : HmacCtx onExit pl) :
    H.ext.calls 2 3 (gprV4Spec 3 3 1 (memcpySpec H.dqKey (List.replicate H.key.length 0#8) H.key)) := by
  unfold ext hmacExt; simp [ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam, ProofLib.Arm64.V4.Arm64EnvCtx.withCall]

private theorem ext_alloc (H : HmacCtx onExit pl) (p s : Nat) :
    H.ext.calls 4 2 (gprV4Spec 2 2 1 (rdlAllocSpec H.heap H.block p s H.mallocStack)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (p, s))))))))

private theorem ext_hash256 (H : HmacCtx onExit pl) (dst : BitVec 64) :
    H.ext.calls 10 4 (gprV4Spec 4 5 0 (haclHash256Spec dst (List.replicate 32 0#8) H.keyPtr H.dqKey H.key)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ dst))))))

private theorem ext_nblocks (H : HmacCtx onExit pl) (n : Nat) (inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stPtr : BitVec 64) (st : ShaState) :
    H.ext.calls 13 4 (gprV4Spec 4 5 0 (haclSha256UpdateNblocksSpec n inPtr dq bs stPtr st)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (n, inPtr, dq, bs, stPtr, st))))))

private theorem ext_dealloc (H : HmacCtx onExit pl) (ptr : BitVec 64) (req p s : Nat) :
    H.ext.calls 23 8 (gprV4Spec 8 3 0 (freeBlockBudgetSpec H.heap H.block ptr req p s H.freeStack)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, req, p, s)))))

private theorem ext_update_last (H : HmacCtx onExit pl) (tot rem : Nat) (inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stPtr : BitVec 64) (st : ShaState) :
    H.ext.calls 24 9 (gprV4Spec 9 6 0 (haclSha256UpdateLastSpec tot rem inPtr dq bs stPtr st)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (tot, rem, inPtr, dq, bs, stPtr, st))))

private theorem ext_finish (H : HmacCtx onExit pl) (stPtr : BitVec 64) (dq : Dfrac)
    (st : ShaState) (dstPtr : BitVec 64) (dst : List (BitVec 8)) :
    H.ext.calls 25 6 (gprV4Spec 6 4 0 (haclSha256FinishSpec stPtr dq st dstPtr dst)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (stPtr, dq, st, dstPtr, dst)))

private theorem ext_finish_uninit (H : HmacCtx onExit pl) (stPtr : BitVec 64) (dq : Dfrac)
    (st : ShaState) (dstPtr : BitVec 64) :
    H.ext.calls 25 6 (gprV4Spec 6 4 0 (haclSha256FinishUninitSpec stPtr dq st dstPtr)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_prev
    (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (stPtr, dq, st, dstPtr))

private theorem ext_init (H : HmacCtx onExit pl) (stPtr : BitVec 64) (old : List (BitVec 8)) :
    H.ext.calls 26 7 (gprV4Spec 7 2 0 (haclSha256InitSpec stPtr old)) := by
  unfold ext hmacExt
  exact ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ _ _ _ (stPtr, old)

end HmacCtx

/-! ## 3. Shared V5 Continuations (`B43`, `B42`, `B30`, `B29`, `B27`, `B11`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private theorem hmac_l2_allocas :
    hmacLibcruxHmac_l2.allocas = [{ size := 128, align := 16 }] := rfl

private theorem sep_intro_ptsTo_nil (p : BitVec 64) (P : SepProp) : P ⊢ ptsTo p .full [] ∗ P := by
  rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl

private theorem ptsToUninit_merge_off (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) = ptsToUninit p (a + b) :=
  (AtomSep.ptsToUninit_split p a b h).symm

private theorem hmac_blk43_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64) (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (hout_nz : outPtr ≠ 0#64) (hout_al : outPtr.toNat % 16 = 0)
    (hout_va : outPtr.toNat + 32 ≤ USER_VA_LIMIT) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (outerSt : ShaState) :
    (ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) ∗
      ptsToUninit (ab 0 + 32#64) 32 ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes outerSt) ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
      ptsToUninit outPtr 32 ∗ H.block outPtr 32 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - hmacPhysCost) (H.slotsAvail - hmacSlotsCost)) ⊢
    (H.blkCtx ab).wpBlk 43
      [.int .w64 outPtr, .int .w64 H.sretPtr, .int .w64 H.tagCand] := by
  have htag_len : (hmacWith sha256CompressState H.key H.data).length = 32 :=
    hmacWith_length sha256CompressState H.key H.data
  rw [ptsTo32_eq_2x16 (ab 0) .full htag_len]
  prog_alloca_split outPtr into [16, 16]
  prog_alloca_split H.sretPtr into [8, 8, 8]
  prog_enter
  prog_steps_block
  prog_enter
  prog_steps_block
  have hsel : (if ProofLib.V4.evalCmpPred (ProofLib.V4.L2.cmpPredInvert ProofLib.V4.CmpPred.uge)
        ProofLib.V4.W.w64 H.tagCand (BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32) = true
      then H.tagCand else BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32) =
      BitVec.ofNat 64 (hmacTagOutLen H.tagOpt) := by
    have h1 : ProofLib.V4.evalCmpPred (ProofLib.V4.L2.cmpPredInvert ProofLib.V4.CmpPred.uge)
        ProofLib.V4.W.w64 H.tagCand (BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32) =
        decide (H.tagCand.toNat < 32) := by
      simp only [ProofLib.V4.evalCmpPred, ProofLib.V4.L2.cmpPredInvert, BitVec.ult,
        show (BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32).toNat = 32 from rfl]
    rw [h1, show BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32 = 32#64 from rfl]
    exact tagSel_val H.htag
  rw [hsel, show BitVec.zeroExtend ProofLib.V4.W.w64.bits 32#32 = 32#64 from rfl]
  dsimp only [HmacCtx.blkCtx, HmacCtx.finalPost, HmacCtx.abiPost,
    ProofLib.Arm64.V4.Bridges.matchGprList, libcruxHmacSha256Spec, Val.encodeLE]
  have hout_join : (ptsTo outPtr .full (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 0)) ∗
      ptsTo (outPtr + 16#64) .full (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 16))) =
      ptsTo outPtr .full (hmacWith sha256CompressState H.key H.data) :=
    (ptsTo32_eq_2x16 outPtr .full htag_len).symm
  have hab_join : (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 0)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 16))) =
      ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) :=
    (ptsTo32_eq_2x16 (ab 0) .full htag_len).symm
  rw [hab_join]
  ipm enter as [hs16, hs8, hs0, ho1, ho0, hab0p, hu32, hst, hu96, hbout, hkey, hdata, hheap]
  ipm have hout consuming [ho0, ho1] by Entails.of_eq hout_join
  ipm update hu0 consuming hab0p by AtomSep.IPM.ptsTo_reclaim_len 32 htag_len
  ipm update hu64 consuming hst by AtomSep.IPM.ptsTo_reclaim_len 32 (length_shaStateBytes outerSt)
  ipm have hu0_64 consuming [hu0, hu32] by
    Entails.of_eq (ptsToUninit_merge_off (ab 0) 32 32 (by decide))
  ipm have hu64_64 consuming [hu64, hu96] by
    Entails.of_eq (show (ptsToUninit (ab 0 + 64#64) 32 ∗ ptsToUninit (ab 0 + 96#64) 32) = ptsToUninit (ab 0 + 64#64) 64 by
      rw [show ab 0 + 96#64 = (ab 0 + 64#64) + BitVec.ofNat 64 32 by bv_solve]
      exact ptsToUninit_merge_off (ab 0 + 64#64) 32 32 (by decide))
  ipm have hu128 consuming [hu0_64, hu64_64] by
    Entails.of_eq (ptsToUninit_merge_off (ab 0) 64 64 (by decide))
  ipm update intro
  ipm goal split left [hu128]
  · ipm exit
    rw [hmac_l2_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
    ipm enter as [_, hu128]
    ipm goal split
    · exact hab0
    · ipm frame!
  · ipm goal exists outPtr
    ipm goal split
    · exact ⟨hout_nz, hout_al, hout_va, hout_bnd⟩
    · ipm exit; unfold ptsToU64; ipm enter; ipm frame!

set_option maxRecDepth 8192 in
private theorem hmac_blk42_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64)
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (totLen remLen : Nat) (remPtr : BitVec 64) (dqRem : Dfrac) (remSlice : List (BitVec 8))
    (st0 : ShaState) (hrem_le : remLen ≤ 64) (hrem_len : remLen ≤ remSlice.length)
    (hrem_bnd : remPtr.toNat + remSlice.length ≤ 2 ^ 64) (hrem_lt64 : remSlice.length < 2 ^ 64)
    (htot_lt64 : totLen < 2 ^ 64)
    (hinner_eq : (haclUpdateLastState sha256CompressState totLen (remSlice.take remLen) st0).toList.flatMap (toBEBytes 4) =
      libcruxHmacInnerPure sha256CompressState H.ipad H.data)
    (useIpad : Bool)
    (huse : useIpad = true → remPtr = P.i ∧ dqRem = .full ∧ remSlice = H.ipad)
    (frame : SepProp)
    (hrestore : ((if useIpad then emp else ptsTo remPtr dqRem remSlice) ∗ frame) ⊢
      ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data) :
    (ptsToUninit (ab 0) 64 ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes st0) ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗ H.PadBufs P H.ipad ∗
      (if useIpad then emp else ptsTo remPtr dqRem remSlice) ∗ frame ∗ H.heap H.p3 H.s3) ⊢
    (H.blkCtx ab).wpBlk 42
      [.int .w64 (BitVec.ofNat 64 totLen), .int .w64 (BitVec.ofNat 64 remLen), .int .w64 remPtr,
       .int .w64 (BitVec.ofNat 64 remSlice.length), .int .w64 (ab 0 + 64#64),
       .int .w64 H.sretPtr, .int .w64 P.i, .int .w64 P.o, .int .w64 H.tagCand, .int .w64 P.k] := by
  have hipad_len := H.hipad_len; have hopad_len := H.hopad_len; have hk0_len := H.hk0_len
  have hab64 := HmacCtx.ab64_bnd hab0
  rcases P with ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
  have hrem_swap : (ptsTo ipadPtr .full H.ipad ∗ (if useIpad then emp else ptsTo remPtr dqRem remSlice)) =
      (ptsTo remPtr dqRem remSlice ∗ (if useIpad then emp else ptsTo ipadPtr .full H.ipad)) := by
    cases useIpad
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact AtomSep.sepConj_comm _ _
    · rcases huse rfl with ⟨rfl, rfl, rfl⟩; rfl
  dsimp only [HmacCtx.PadBufs]
  refine Entails.trans (by
    show _ ⊢ ((ptsTo ipadPtr .full H.ipad ∗ (if useIpad = true then emp else ptsTo remPtr dqRem remSlice)) ∗
      ptsToUninit (ab 0) 64 ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes st0) ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗ ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
      H.block ipadPtr 64 ∗ ptsTo opadPtr .full H.opad ∗ H.block opadPtr 64 ∗ ptsToUninit H.sretPtr 24 ∗
      frame ∗ H.heap H.p3 H.s3)
    sep_perm) ?_
  rw [hrem_swap]
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk]
  rw [show (H.blkCtx ab).fn = hmacLibcruxHmac_l2 from rfl]
  wp_erased_enter_l2
  prog_steps_block
  -- 1. sha256_update_last (inner)
  prog_ext_call! (H.ext_update_last totLen remLen remPtr dqRem remSlice (ab 0 + 64#64) st0) => _
  · dsimp only [regsWithGprs]
    refine ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt htot_lt64, hrem_le, ?_, rfl,
      by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrem_lt64, hrem_len, hrem_bnd, rfl, by decide, hab64⟩
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  refine Entails.trans (by
    show _ ⊢ ((ptsTo remPtr dqRem remSlice ∗ (if useIpad = true then emp else ptsTo ipadPtr .full H.ipad)) ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes (haclUpdateLastState sha256CompressState totLen (remSlice.take remLen) st0)) ∗
      ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
      ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗ H.block ipadPtr 64 ∗
      ptsTo opadPtr .full H.opad ∗ H.block opadPtr 64 ∗ ptsToUninit H.sretPtr 24 ∗
      frame ∗ H.heap H.p3 H.s3)
    sep_perm) ?_
  rw [← hrem_swap]
  prog_steps_block
  let innerSt := haclUpdateLastState sha256CompressState totLen (remSlice.take remLen) st0
  -- 2. sha256_finish (inner → ipadPtr)
  prog_ext_call! (H.ext_finish (ab 0 + 64#64) .full innerSt ipadPtr H.ipad) => _
  · dsimp only [regsWithGprs]; exact ⟨rfl, by decide, hab64, rfl, by decide, by omega, by omega⟩
  let inner := libcruxHmacInnerPure sha256CompressState H.ipad H.data
  have hinner_len : inner.length = 32 := by
    dsimp only [inner]; rw [libcruxHmacInnerPure_eq_sha256With _ _ _ hipad_len, sha256With_length]
  rw [show innerSt.toList.flatMap (toBEBytes 4) = inner from hinner_eq]
  prog_steps_block
  -- 3. sha256_init (outer)
  prog_ext_call! (H.ext_init (ab 0 + 64#64) (shaStateBytes innerSt)) => _
  · dsimp only [regsWithGprs]; exact ⟨rfl, by decide, length_shaStateBytes innerSt, hab64⟩
  prog_steps_block
  -- 4. sha256_update_nblocks (64, opadPtr)
  prog_ext_call! (H.ext_nblocks 64 opadPtr .full H.opad (ab 0 + 64#64) sha256IV) => _
  · dsimp only [regsWithGprs]
    exact ⟨by decide, rfl, rfl, hopad_len.symm, by omega, by omega, by omega, rfl, by decide, hab64⟩
  rw [foldl_single_block H.opad hopad_len]
  prog_steps_block
  -- 5. sha256_update_nblocks (0, ipadPtr)
  refine Entails.trans (sep_intro_ptsTo_nil ipadPtr _) ?_
  prog_ext_call! (H.ext_nblocks 0 ipadPtr .full [] (ab 0 + 64#64) (sha256CompressState sha256IV H.opad)) => _
  · dsimp only [regsWithGprs]
    exact ⟨by decide, rfl, rfl, rfl, by omega, by decide, by simp; have := ipadPtr.isLt; omega, rfl, by decide, hab64⟩
  rw [List.take_nil, chunks64_of_length_lt (by decide), List.foldl_nil, AtomSep.ptsTo_nil]
  prog_steps_block
  -- 6. sha256_update_last (96, 32, ipadPtr)
  have hcomb_len : (inner ++ H.ipad.drop 32).length = 64 := by
    rw [List.length_append, hinner_len, List.length_drop, hipad_len]
  prog_ext_call! (H.ext_update_last 96 32 ipadPtr .full (inner ++ H.ipad.drop 32) (ab 0 + 64#64)
    (sha256CompressState sha256IV H.opad)) => _
  · dsimp only [regsWithGprs]
    exact ⟨rfl, by omega, rfl, rfl, hcomb_len.symm, by omega, by omega, rfl, by decide, hab64⟩
  have htake_inner : (inner ++ H.ipad.drop 32).take 32 = inner := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake_inner]
  prog_steps_block
  let outerSt := haclUpdateLastState sha256CompressState 96 inner (sha256CompressState sha256IV H.opad)
  -- 7. sha256_finish_uninit (outer → ab 0)
  prog_alloca_split (ab 0) into [32, 32]
  prog_ext_call! (H.ext_finish_uninit (ab 0 + 64#64) .full outerSt (ab 0)) => _
  · dsimp only [regsWithGprs]; exact ⟨rfl, by decide, hab64, rfl, by decide, by omega⟩
  rw [show outerSt.toList.flatMap (toBEBytes 4) = hmacWith sha256CompressState H.key H.data from
    libcruxHmacPure_eq_hmacWith H.key H.data]
  -- Reclaim opad, ipad, keyBuf to uninit and restore key/data via hrestore before deallocs
  prog_steps_block
  have : ∀ sym cc argVars rest env k, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps (progArch arm64V4Arch .erased (H.blkCtx ab).prog (H.blkCtx ab).ext
        (H.blkCtx ab).cfg (H.blkCtx ab).onExit) .erased (H.blkCtx ab).ext (H.blkCtx ab).cfg
        (H.blkCtx ab).ab (H.blkCtx ab).onExit (.call sym cc argVars :: rest) env k) :=
    fun sym cc argVars rest env k =>
      ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall (H.blkCtx ab).prog (H.blkCtx ab).ext
        (H.blkCtx ab).cfg (H.blkCtx ab).ab (H.blkCtx ab).onExit sym cc argVars rest env k
  ipm enter as [[hst, htag], hipad, _, hopad, hremOpt, hu32, hu96, hkbuf, hbk, hbi, hbo, hsret, hframe, hheap]
  ipm have [hkey, hdata] consuming [hremOpt, hframe] by hrestore
  ipm update huo consuming hopad by AtomSep.IPM.ptsTo_reclaim_len 64 hopad_len
  ipm update hui consuming hipad by AtomSep.IPM.ptsTo_reclaim_len 64 hcomb_len
  ipm update huk consuming hkbuf by AtomSep.IPM.ptsTo_reclaim_len 64 hk0_len
  ipm exit
  -- 8–10. dealloc opad, ipad, keyBuf
  prog_ext_call! (H.ext_dealloc opadPtr 64 H.p3 H.s3) => _
  rw [freePhysRefund_64, Nat.add_zero]
  prog_steps_block
  prog_ext_call! (H.ext_dealloc ipadPtr 64 H.p3 H.s3) => _
  rw [freePhysRefund_64, Nat.add_zero]
  prog_steps_block
  prog_ext_call! (H.ext_dealloc keyBufPtr 64 H.p3 H.s3) => _
  rw [freePhysRefund_64, Nat.add_zero]
  -- 11–12. rust_no_alloc_shim + rust_alloc(32, 1)
  prog_ext_call! H.ext_shim => _
  prog_steps_block
  prog_ext_call (H.ext_alloc H.p3 H.s3) with
    (ptsTo (ab 0 + 64#64) .full (shaStateBytes outerSt) ∗
     ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) ∗
     ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
     ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
  · refine Entails.trans (by
      show _ ⊢ H.heap H.p3 H.s3 ∗
        (ptsTo (ab 0 + 64#64) .full (shaStateBytes outerSt) ∗
         ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) ∗
         ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
         ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
      ipm enter; ipm frame!) ?_
    dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
    ipm enter as [hheap, hrest]
    ipm goal split left [hheap]
    · ipm goal split
      · refine ⟨by decide, max_malloc_ge_32, by decide, by decide, ?_, ?_⟩
        · have := H.hphys; dsimp only [HmacCtx.p3, hmacPhysCost] at this ⊢
          rw [show (32#64).toNat = 32 from rfl]; omega
        · have := H.hslots; dsimp only [HmacCtx.s3, hmacSlotsCost] at this ⊢
          rw [show (32#64).toNat = 32 from rfl]; omega
      · ipm frame!
    · ipm frame!
  intro rs
  rcases rs with _ | ⟨r0, rs'⟩
  · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as [pure hfalse, _]; exact hfalse.elim
  · cases r0 with
    | int w outPtr =>
      cases w with
      | w64 =>
        rcases rs' with _ | ⟨_, _⟩
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
          ipm enter as [[pure hout, houtBuf, hbout, hheap], hrest]
          rcases hout with ⟨hout_nz, hout_al, hout_va, hout_bnd⟩
          have hp_eq : H.p3 - mallocPhysCost (32#64).toNat = H.physAvail - hmacPhysCost := by
            have := H.hphys; dsimp only [HmacCtx.p3, hmacPhysCost] at this ⊢
            rw [show (32#64).toNat = 32 from rfl]; omega
          have hs_eq : H.s3 - mallocSlotsCost (32#64).toNat = H.slotsAvail - hmacSlotsCost := by
            have := H.hslots; dsimp only [HmacCtx.s3, hmacSlotsCost] at this ⊢
            rw [show (32#64).toNat = 32 from rfl]; omega
          ipm exit
          rw [hp_eq, hs_eq]
          prog_steps_block
          rw [beq_eq_false_iff_ne.mpr hout_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hmac_blk43_ok H ab hab0 outPtr hout_nz hout_al hout_va hout_bnd outerSt)
          ipm enter; ipm frame!
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm enter as [pure hfalse, _]; exact hfalse.elim
      | _ =>
        dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm enter as [pure hfalse, _]; exact hfalse.elim
    | _ =>
      dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [pure hfalse, _]; exact hfalse.elim

set_option maxRecDepth 4096 in
private theorem hmac_blk30_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64)
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (hd_pos : 0 < H.data.length) (hd32 : H.data.length < 2 ^ 32)
    (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 64 ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes sha256IV) ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗ H.PadBufs P H.ipad ∗
      ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗ H.heap H.p3 H.s3) ⊢
    (H.blkCtx ab).wpBlk 30
      [.int .w64 (BitVec.ofNat 64 H.data.length), .int .w64 H.sretPtr, .int .w64 H.dataPtr,
       .int .w64 (BitVec.ofNat 64 H.data.length), .int .w64 P.i, .int .w64 P.o,
       .int .w64 H.tagCand, .int .w64 P.k] := by
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk]
  rw [show (H.blkCtx ab).fn = hmacLibcruxHmac_l2 from rfl]
  wp_erased_enter_l2
  prog_steps_block
  obtain ⟨hw25, hw26, hnblk_lt, hrem_pos, hrem_le⟩ := hmac_nonempty_nblk_arith hd_pos hd32
  set nblk : Nat := 64 * ((H.data.length - 1) / 64)
  have htrunc : BitVec.truncate 32 (BitVec.ofNat 64 H.data.length) = BitVec.ofNat 32 H.data.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_ofNat]
  rw [htrunc]
  have hcond_eq :
      (((if (BitVec.ofNat 32 H.data.length >>> 6).ult 1#32 = true then 0#32 else 1#32) &&&
        if (BitVec.ofNat 32 H.data.length &&& 63#32 != 0#32) = true then 0#32 else 1#32) != 0#32) =
      (decide (1 ≤ (BitVec.ofNat 32 H.data.length >>> 6).toNat) &&
        ((BitVec.ofNat 32 H.data.length &&& 0x3f#32) == 0#32)) := by
    bv_solve
  rw [hcond_eq]
  change _ ⊢ if (BitVec.ofNat 64 H.data.length).ult (BitVec.zeroExtend 64 _) = true then _ else _
  rw [hw25]
  have hz_nblk : BitVec.zeroExtend 64 (BitVec.ofNat 32 nblk) = BitVec.ofNat 64 nblk := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hz_nblk]
  have hult_false : (BitVec.ofNat 64 H.data.length).ult (BitVec.ofNat 64 nblk) = false := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [hult_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  prog_steps_block
  have hab64 := HmacCtx.ab64_bnd hab0
  have hipad_len := H.hipad_len
  dsimp only [HmacCtx.PadBufs]
  -- 1. sha256_update_nblocks(64, P.i)
  prog_ext_call! (H.ext_nblocks 64 P.i .full H.ipad (ab 0 + 64#64) sha256IV) => _
  · dsimp only [regsWithGprs]
    exact ⟨by decide, rfl, rfl, by rw [hipad_len]; rfl, by omega, by omega, by rw [hipad_len]; exact P.hib,
      rfl, by decide, hab64⟩
  rw [foldl_single_block H.ipad hipad_len]
  prog_steps_block
  -- 2. sha256_update_nblocks(nblk, H.dataPtr) on H.data.take nblk
  rw [ptsTo_take_drop_eq H.dataPtr H.dqData H.data (k := nblk) (by omega) (by omega)]
  have htake_len : (H.data.take nblk).length = nblk := List.length_take_of_le (by omega)
  prog_ext_call! (H.ext_nblocks nblk H.dataPtr H.dqData (H.data.take nblk) (ab 0 + 64#64)
    (sha256CompressState sha256IV H.ipad)) => _
  · dsimp only [regsWithGprs]
    refine ⟨by omega, ?_, rfl, ?_, by omega, by omega, by omega, rfl, by decide, hab64⟩
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_ofNat]
    · rw [htake_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htake_nblk : (H.data.take nblk).take (64 * (nblk / 64)) = H.data.take nblk :=
    List.take_of_length_le (by rw [htake_len]; omega)
  rw [htake_nblk]
  prog_steps_block
  -- Normalize br 42 arguments and call hmac_blk42_ok
  have hcond1 :
      ((((if (BitVec.ofNat 32 H.data.length >>> 6).ult 1#32 = true then 0#32 else 1#32) &&&
          if (BitVec.ofNat 32 H.data.length &&& 63#32 != 0#32) = true then 0#32 else 1#32) &&& 1#32) != 0#32) =
      (decide (1 ≤ (BitVec.ofNat 32 H.data.length >>> 6).toNat) &&
        ((BitVec.ofNat 32 H.data.length &&& 0x3f#32) == 0#32)) := by
    bv_solve
  rw [htrunc, hcond1, hw26]
  have hz_rem : BitVec.zeroExtend 64 (BitVec.ofNat 32 (H.data.length - nblk)) =
      BitVec.ofNat 64 (H.data.length - nblk) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have htot_eq : BitVec.ofNat 64 nblk + BitVec.ofNat 64 (H.data.length - nblk) + 64#64 =
      BitVec.ofNat 64 (64 + H.data.length) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsub_eq : BitVec.ofNat 64 H.data.length - BitVec.ofNat 64 nblk = BitVec.ofNat 64 (H.data.length - nblk) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdrop_len : (H.data.drop nblk).length = H.data.length - nblk := List.length_drop
  have hdrop_bnd : (H.dataPtr + BitVec.ofNat 64 nblk).toNat + (H.data.drop nblk).length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hdrop_len,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hinner_eq :
      (haclUpdateLastState sha256CompressState (64 + H.data.length) ((H.data.drop nblk).take (H.data.length - nblk))
        ((chunks64 (H.data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV H.ipad))).toList.flatMap
        (toBEBytes 4) =
      libcruxHmacInnerPure sha256CompressState H.ipad H.data := by
    rw [List.take_of_length_le (by rw [hdrop_len])]
    unfold libcruxHmacInnerPure
    rw [show H.data.isEmpty = false from List.isEmpty_eq_false_iff.mpr (by intro he; simp [he] at hd_pos)]
    rfl
  rw [hz_rem, htot_eq, hsub_eq]
  have hblk42 := hmac_blk42_ok H ab hab0 P (64 + H.data.length) (H.data.length - nblk)
    (H.dataPtr + BitVec.ofNat 64 nblk) H.dqData (H.data.drop nblk)
    ((chunks64 (H.data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV H.ipad))
    hrem_le (by rw [hdrop_len]) hdrop_bnd (by rw [hdrop_len]; omega) (by omega)
    hinner_eq false (by intro h; cases h)
    (ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData (H.data.take nblk))
    (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipm enter as [hdrop, [hkey, htake]]
      ipm have hdata consuming [htake, hdrop] by
        Entails.of_eq (ptsTo_take_drop_eq H.dataPtr H.dqData H.data (k := nblk) (by omega) (by omega)).symm
      ipm frame!)
  rw [show (H.data.drop nblk).length = H.data.length - nblk from hdrop_len] at hblk42
  refine Entails.trans ?_ hblk42
  dsimp only [HmacCtx.PadBufs]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm enter; ipm frame!

set_option maxRecDepth 4096 in
private theorem hmac_blk29_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64)
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64) :
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
      ptsToUninit (ab 0) 128 ∗ ptsTo P.k .full H.k0 ∗ H.block P.k 64 ∗
      ptsTo P.i .full H.ipad ∗ H.block P.i 64 ∗ ptsToUninit P.o 64 ∗ H.block P.o 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap H.p3 H.s3) ⊢
    (H.blkCtx ab).wpBlk 29
      [.int .w64 P.o, .int .w64 H.sretPtr, .int .w64 H.dataPtr,
       .int .w64 (BitVec.ofNat 64 H.data.length), .int .w64 P.i,
       .int .w64 H.tagCand, .int .w64 dataNiche, .int .w64 P.k] := by
  dsimp only
  rw [ptsTo64_eq_4x16 P.k .full H.hk0_len]
  rw [show P.k + 48#64 = (P.k + 32#64) + 16#64 by bv_solve]
  prog_alloca_split P.o into [16, 16, 32]
  prog_alloca_split (P.o + 32#64) into [16, 16]
  prog_alloca_split (ab 0) into [64, 32, 32]
  prog_alloca_split (ab 0 + 64#64) into [16, 16]
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk]
  rw [show (H.blkCtx ab).fn = hmacLibcruxHmac_l2 from rfl]
  wp_erased_enter_l2
  prog_steps_block
  have hdn : BitVec.ofNat 64 H.data.length <<< 32 >>> 32 = BitVec.ofNat 64 H.data.length := by
    have hhi := bv_lsr32_of_lt32 hd32
    set dv := BitVec.ofNat 64 H.data.length
    bv_solve
  rw [hdn]
  have hopad_join :
      (ptsTo P.o .full (leBytes128 (word128OfBytesLE H.k0 0 ^^^ 122768540222456229955413583857735982172#128)) ∗
       ptsTo (P.o + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 16 ^^^ 122768540222456229955413583857735982172#128)) ∗
       ptsTo (P.o + 32#64) .full (leBytes128 (word128OfBytesLE H.k0 32 ^^^ 122768540222456229955413583857735982172#128)) ∗
       ptsTo (P.o + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 48 ^^^ 122768540222456229955413583857735982172#128))) =
      ptsTo P.o .full H.opad := by
    rw [show P.o + 32#64 + 16#64 = P.o + 48#64 by bv_solve]
    exact ptsTo64_xor_pad P.o H.hk0_len 122768540222456229955413583857735982172#128 0x5c#8 (by decide)
  have hk0_join :
      (ptsTo P.k .full (leBytes128 (word128OfBytesLE H.k0 0)) ∗
       ptsTo (P.k + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 16)) ∗
       ptsTo (P.k + 32#64) .full (leBytes128 (word128OfBytesLE H.k0 32)) ∗
       ptsTo (P.k + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 48))) =
      ptsTo P.k .full H.k0 := by
    rw [show P.k + 32#64 + 16#64 = P.k + 48#64 by bv_solve]
    exact (ptsTo64_eq_4x16 P.k .full H.hk0_len).symm
  have hiv_join :
      (ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
       ptsTo (ab 0 + 64#64 + 16#64) .full (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0))) =
      ptsTo (ab 0 + 64#64) .full (shaStateBytes sha256IV) :=
    hmac_cst16_iv_ptsTo (ab 0 + 64#64)
  by_cases hd0 : H.data.length = 0
  · have hbeq : (BitVec.ofNat 64 H.data.length == 0#64) = true := by rw [hd0]; rfl
    rw [hbeq]; simp only [↓reduceIte]
    wp_erased_enter_l2
    prog_steps_block
    have hinner_empty :
        (haclUpdateLastState sha256CompressState 64 (H.ipad.take 64) sha256IV).toList.flatMap (toBEBytes 4) =
        libcruxHmacInnerPure sha256CompressState H.ipad H.data := by
      rw [List.take_of_length_le (by rw [H.hipad_len])]
      unfold libcruxHmacInnerPure
      rw [List.eq_nil_of_length_eq_zero hd0]; rfl
    have hblk42 := hmac_blk42_ok H ab hab0 P 64 64 P.i .full H.ipad sha256IV
      le_rfl (by rw [H.hipad_len]) (by rw [H.hipad_len]; exact P.hib) (by rw [H.hipad_len]; decide) (by decide)
      hinner_empty true (fun _ => ⟨rfl, rfl, rfl⟩)
      (ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
      (by simp only [↓reduceIte]; ipm enter; ipm frame!)
    rw [H.hipad_len] at hblk42
    refine Entails.trans ?_ hblk42
    dsimp only [HmacCtx.PadBufs]; simp only [↓reduceIte]
    ipm enter as [hiv1, hiv0, ho3, ho2, ho1, ho0, _, _, [hu0, hu96], hk0s, hbk, hipad, hbi, hbo, hsret, hkey, hdata, hheap]
    ipm have hiv consuming [hiv0, hiv1] by Entails.of_eq hiv_join
    ipm have hopad consuming [ho0, ho1, ho2, ho3] by Entails.of_eq hopad_join
    ipm have hk0 consuming hk0s by Entails.of_eq hk0_join
    ipm frame!
  · have hbeq : (BitVec.ofNat 64 H.data.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hd0 this
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (hmac_blk30_ok H ab hab0 P (by omega) hd32 hd_bnd)
    dsimp only [HmacCtx.PadBufs]
    ipm enter as [hiv1, hiv0, ho3, ho2, ho1, ho0, _, _, [hu0, hu96], hk0s, hbk, hipad, hbi, hbo, hsret, hkey, hdata, hheap]
    ipm have hiv consuming [hiv0, hiv1] by Entails.of_eq hiv_join
    ipm have hopad consuming [ho0, ho1, ho2, ho3] by Entails.of_eq hopad_join
    ipm have hk0 consuming hk0s by Entails.of_eq hk0_join
    ipm frame!

set_option maxRecDepth 4096 in
private theorem hmac_blk27_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64)
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64)
    (keyBufPtr : BitVec 64) (hk_nz : keyBufPtr ≠ 0#64) (x23Val : BitVec 64) :
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
      ptsToUninit (ab 0) 128 ∗
      ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64)) ⊢
    (H.blkCtx ab).wpBlk 27
      [.int .w64 H.sretPtr, .int .w64 H.dataPtr, .int .w64 (BitVec.ofNat 64 H.data.length),
       .int .w64 x23Val, .int .w64 H.tagCand, .int .w64 dataNiche, .int .w64 keyBufPtr] := by
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk]
  rw [show (H.blkCtx ab).fn = hmacLibcruxHmac_l2 from rfl]
  wp_erased_enter_l2
  prog_ext_call! H.ext_shim => _
  prog_steps_block
  prog_ext_call (H.ext_alloc (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64)) with
    (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
      ptsToUninit (ab 0) 128 ∗ ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
  · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
    ipm enter as [_, hc0, hc1, hab, hk0, hbk, hsret, hkey, hdata, hheap]
    ipm goal split left [hheap]
    · ipm goal split
      · refine ⟨by decide, max_malloc_ge_64, by decide, by decide, ?_, ?_⟩
        · have := H.hphys; dsimp only [hmacPhysCost] at this
          rw [show (64#64).toNat = 64 from rfl]; omega
        · have := H.hslots; dsimp only [hmacSlotsCost] at this
          rw [show (64#64).toNat = 64 from rfl]; omega
      · ipm frame!
    · ipm frame!
  intro rs
  rcases rs with _ | ⟨r0, rs'⟩
  · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as [pure hfalse, _]; exact hfalse.elim
  · cases r0 with
    | int w ipadPtr =>
      cases w with
      | w64 =>
        rcases rs' with _ | ⟨_, _⟩
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
          ipm enter as [[pure hipad, hipadBuf, hbi, hheap], hrest]
          rcases hipad with ⟨hi_nz, _, _, hi_bnd⟩
          ipm exit
          prog_steps_block
          prog_branch
          wp_erased_enter_l2
          rw [show (64#64).toNat = 64 from rfl] at hi_bnd ⊢
          rw [ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len,
              show keyBufPtr + 48#64 = (keyBufPtr + 32#64) + 16#64 by bv_solve]
          prog_alloca_split ipadPtr into [16, 16, 32]
          prog_alloca_split (ipadPtr + 32#64) into [16, 16]
          prog_steps_block
          prog_ext_call! H.ext_shim => _
          prog_steps_block
          have hipad_join :
              (ptsTo ipadPtr .full (leBytes128 (word128OfBytesLE H.k0 0 ^^^ 72059795347963439321655799220845033014#128)) ∗
               ptsTo (ipadPtr + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 16 ^^^ 72059795347963439321655799220845033014#128)) ∗
               ptsTo (ipadPtr + 32#64) .full (leBytes128 (word128OfBytesLE H.k0 32 ^^^ 72059795347963439321655799220845033014#128)) ∗
               ptsTo (ipadPtr + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 48 ^^^ 72059795347963439321655799220845033014#128))) =
              ptsTo ipadPtr .full H.ipad := by
            rw [show ipadPtr + 32#64 + 16#64 = ipadPtr + 48#64 by bv_solve]
            exact ptsTo64_xor_pad ipadPtr H.hk0_len 72059795347963439321655799220845033014#128 0x36#8 (by decide)
          have hk0_join :
              (ptsTo keyBufPtr .full (leBytes128 (word128OfBytesLE H.k0 0)) ∗
               ptsTo (keyBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 16)) ∗
               ptsTo (keyBufPtr + 32#64) .full (leBytes128 (word128OfBytesLE H.k0 32)) ∗
               ptsTo (keyBufPtr + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE H.k0 48))) =
              ptsTo keyBufPtr .full H.k0 := by
            rw [show keyBufPtr + 32#64 + 16#64 = keyBufPtr + 48#64 by bv_solve]
            exact (ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len).symm
          prog_ext_call (H.ext_alloc (H.physAvail - mallocPhysCost 64 - mallocPhysCost 64)
            (H.slotsAvail - mallocSlotsCost 64 - mallocSlotsCost 64)) with
            (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
                (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
              ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
                (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
              ptsToUninit (ab 0) 128 ∗ ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
              ptsTo ipadPtr .full H.ipad ∗ H.block ipadPtr 64 ∗
              ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
          · refine Entails.trans (by
              show _ ⊢ H.heap (H.physAvail - mallocPhysCost 64 - mallocPhysCost 64)
                  (H.slotsAvail - mallocSlotsCost 64 - mallocSlotsCost 64) ∗
                (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
                    (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
                  ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
                    (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
                  ptsToUninit (ab 0) 128 ∗ ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
                  ptsTo ipadPtr .full H.ipad ∗ H.block ipadPtr 64 ∗
                  ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
              ipm enter as [_, hi3, hi2, hi1, hi0, _, [hbi, hheap], hc0, hc1, hab, hk0s, hbk, hsret, hkey, hdata]
              ipm have hipad consuming [hi0, hi1, hi2, hi3] by Entails.of_eq hipad_join
              ipm have hk0 consuming hk0s by Entails.of_eq hk0_join
              ipm frame!) ?_
            dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
            ipm enter as [hheap, hrest]
            ipm goal split left [hheap]
            · ipm goal split
              · refine ⟨by decide, max_malloc_ge_64, by decide, by decide, ?_, ?_⟩
                · have := H.hphys; dsimp only [hmacPhysCost] at this
                  rw [show (64#64).toNat = 64 from rfl]; omega
                · have := H.hslots; dsimp only [hmacSlotsCost] at this
                  rw [show (64#64).toNat = 64 from rfl]; omega
              · ipm frame!
            · ipm frame!
          intro rs2
          rcases rs2 with _ | ⟨r1, rs2'⟩
          · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
            ipm enter as [pure hfalse, _]; exact hfalse.elim
          · cases r1 with
            | int w2 opadPtr =>
              cases w2 with
              | w64 =>
                rcases rs2' with _ | ⟨_, _⟩
                · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocSpec, regsWithGprs]
                  ipm enter as [[pure hopad, hopadBuf, hbo, hheap], hrest]
                  rcases hopad with ⟨ho_nz, _, _, ho_bnd⟩
                  rw [show (64#64).toNat = 64 from rfl] at ho_bnd
                  have hp3_eq : H.physAvail - mallocPhysCost 64 - mallocPhysCost 64 - mallocPhysCost (64#64).toNat = H.p3 := by
                    dsimp only [HmacCtx.p3]; rw [show (64#64).toNat = 64 from rfl]; omega
                  have hs3_eq : H.slotsAvail - mallocSlotsCost 64 - mallocSlotsCost 64 - mallocSlotsCost (64#64).toNat = H.s3 := by
                    dsimp only [HmacCtx.s3]; rw [show (64#64).toNat = 64 from rfl]; omega
                  ipm exit
                  rw [hp3_eq, hs3_eq, show (64#64).toNat = 64 from rfl]
                  prog_steps_block
                  rw [beq_eq_false_iff_ne.mpr ho_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans ?_
                    (hmac_blk29_ok H ab hab0 ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩ hd32 hd_bnd)
                  ipm enter; ipm frame!
                · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
                  ipm enter as [pure hfalse, _]; exact hfalse.elim
              | _ =>
                dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
                ipm enter as [pure hfalse, _]; exact hfalse.elim
            | _ =>
              dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
              ipm enter as [pure hfalse, _]; exact hfalse.elim
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm enter as [pure hfalse, _]; exact hfalse.elim
      | _ =>
        dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm enter as [pure hfalse, _]; exact hfalse.elim
    | _ =>
      dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [pure hfalse, _]; exact hfalse.elim

set_option maxRecDepth 4096 in
private theorem hmac_blk11_ok (H : HmacCtx onExit pl)
    (ab : AllocaId → BitVec 64)
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hk32 : H.key.length < 2 ^ 32) (hk_bnd : H.keyPtr.toNat + H.key.length ≤ 2 ^ 64)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64)
    (keyBufPtr : BitVec 64) (hk_nz : keyBufPtr ≠ 0#64) (hkbuf_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64) :
    let keyNiche := BitVec.zeroExtend 64 512#32 ||| BitVec.ofNat 64 H.key.length <<< 32
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
      ptsToUninit (ab 0) 128 ∗
      ptsTo keyBufPtr .full (List.replicate 64 0#8) ∗ H.block keyBufPtr 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64)) ⊢
    (H.blkCtx ab).wpBlk 11
      [.int .w64 keyBufPtr, .int .w64 H.sretPtr, .int .w64 H.dataPtr,
       .int .w64 (BitVec.ofNat 64 H.data.length), .int .w64 (BitVec.ofNat 64 H.key.length),
       .int .w64 H.keyPtr, .int .w64 keyNiche, .int .w64 H.tagCand, .int .w64 dataNiche] := by
  dsimp only [ProofLib.Core.V5.MidBlockCtx.wpBlk]
  rw [show (H.blkCtx ab).fn = hmacLibcruxHmac_l2 from rfl]
  wp_erased_enter_l2
  prog_steps_block
  have hkn : (BitVec.zeroExtend 64 512#32 ||| BitVec.ofNat 64 H.key.length <<< 32) >>> 32 =
      BitVec.ofNat 64 H.key.length := by
    have hhi := bv_lsr32_of_lt32 hk32
    set kv := BitVec.ofNat 64 H.key.length
    bv_solve
  rw [hkn]
  have hk_toNat : (BitVec.ofNat 64 H.key.length).toNat = H.key.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hkey65 : 65 ≤ H.key.length
  · have hule : (65#64).ule (BitVec.ofNat 64 H.key.length) = true := by
      rw [BitVec.ule, hk_toNat]; exact decide_eq_true hkey65
    rw [hule]; simp only [↓reduceIte]
    wp_erased_enter_l2
    prog_steps_block
    rw [ptsTo_rep64_split keyBufPtr (k := 32) (by decide)]
    prog_ext_call! (H.ext_hash256 keyBufPtr) => _
    · dsimp only [regsWithGprs]
      refine ⟨rfl, by decide, by decide, by rw [List.length_replicate]; omega, rfl, hk_toNat, hk32, hk_bnd, ?_⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_ofNat]
    wp_erased_term
    have hk0_eq : sha256With sha256CompressState H.key ++ List.replicate 32 0#8 = H.k0 := by
      dsimp only [HmacCtx.k0]; rw [libcruxHmacKeyBlock_eq]; simp only [show 64 < H.key.length by omega, ↓reduceIte,
        sha256With_length]; rfl
    have hkbuf_join :
        (ptsTo keyBufPtr .full (sha256With sha256CompressState H.key ++ (List.replicate 32 0#8).drop 32) ∗
         ptsTo (keyBufPtr + BitVec.ofNat 64 32) .full (List.replicate (64 - 32) 0#8)) =
        ptsTo keyBufPtr .full H.k0 := by
      rw [List.drop_of_length_le (by simp), List.append_nil, ← hk0_eq,
          show (64 - 32 : Nat) = 32 from rfl]
      have hlen : (sha256With sha256CompressState H.key).length = 32 := sha256With_length _ _
      conv_rhs => rw [ptsTo_append (by rw [hlen, List.length_replicate]; decide), hlen]
    refine Entails.trans ?_ (hmac_blk27_ok H ab hab0 hd32 hd_bnd keyBufPtr hk_nz (BitVec.ofNat 64 H.key.length))
    ipm enter as [[hk1, hkey], hc0, hc1, hab, hk2, hbk, hsret, hdata, hheap]
    ipm have hk0 consuming [hk1, hk2] by Entails.of_eq hkbuf_join
    ipm frame!
  · have hule : (65#64).ule (BitVec.ofNat 64 H.key.length) = false := by
      rw [BitVec.ule, hk_toNat]; exact decide_eq_false hkey65
    rw [hule]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    prog_steps_block
    have hult_self : (BitVec.ofNat 64 H.key.length).ult (BitVec.ofNat 64 H.key.length) = false := by
      rw [BitVec.ult]; exact decide_eq_false (Nat.lt_irrefl _)
    rw [hult_self]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    prog_steps_block
    rw [ptsTo_rep64_split keyBufPtr (k := H.key.length) (by omega)]
    prog_ext_call H.ext_memcpy with
      (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
          (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
        ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
          (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
        ptsToUninit (ab 0) 128 ∗
        ptsTo (keyBufPtr + BitVec.ofNat 64 H.key.length) .full (List.replicate (64 - H.key.length) 0#8) ∗
        H.block keyBufPtr 64 ∗ ptsToUninit H.sretPtr 24 ∗ ptsTo H.dataPtr H.dqData H.data ∗
        H.heap (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64))
    · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, memcpySpec, regsWithGprs]
      ipm enter as [hc0, hc1, hab, [hk1, hk2], hbk, hsret, hkey, hdata, hheap]
      ipm goal split left [hk1, hkey]
      · ipm goal split
        · exact ⟨by rw [List.length_replicate, hk_toNat], hk_toNat.symm, by rw [hk_toNat]; omega,
            by rw [hk_toNat]; exact hk_bnd⟩
        · ipm frame!
      · ipm frame!
    intro rs
    rcases rs with _ | ⟨r0, rs'⟩
    · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [pure hfalse, _]; exact hfalse.elim
    · cases r0 with
      | int w _ret =>
        cases w with
        | w64 =>
          rcases rs' with _ | ⟨_, _⟩
          · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, memcpySpec, regsWithGprs]
            wp_erased_term
            have hk0_eq : H.key ++ List.replicate (64 - H.key.length) 0#8 = H.k0 := by
              dsimp only [HmacCtx.k0]; rw [libcruxHmacKeyBlock_eq]; simp only [show ¬(64 < H.key.length) by omega, ↓reduceIte]; rfl
            have hkbuf_join :
                (ptsTo keyBufPtr .full H.key ∗
                 ptsTo (keyBufPtr + BitVec.ofNat 64 H.key.length) .full (List.replicate (64 - H.key.length) 0#8)) =
                ptsTo keyBufPtr .full H.k0 := by
              rw [← hk0_eq]
              conv_rhs => rw [ptsTo_append (by rw [List.length_replicate]; omega)]
            refine Entails.trans ?_ (hmac_blk27_ok H ab hab0 hd32 hd_bnd keyBufPtr hk_nz (BitVec.ofNat 64 H.key.length))
            ipm enter as [[hk1, hkey, pure _], hc0, hc1, hab, hk2, hbk, hsret, hdata, hheap]
            ipm have hk0 consuming [hk1, hk2] by Entails.of_eq hkbuf_join
            ipm frame!
          · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
            ipm enter as [pure hfalse, _]; exact hfalse.elim
        | _ =>
          dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm enter as [pure hfalse, _]; exact hfalse.elim
      | _ =>
        dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm enter as [pure hfalse, _]; exact hfalse.elim

end Blocks

/-! ## 4. Exported `AbiCallOk` Contracts -/

set_option maxRecDepth 4096 in
theorem libcrux_hmac_sha256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  rw [hpl.sym_libcrux_hmac]
  let abi := libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    physAvail slotsAvail callocStack mallocStack freeStack
  have hLinked := hmacProgLinked heap block keyPtr dqKey key maxReq physAvail slotsAvail
    callocStack mallocStack freeStack hpl hhmac hmemcpy_code hsym_memcpy hshim halloc_zeroed halloc hdealloc
  refine abiCallOk_of_wpProgCall_sret_first (sym := 99) (ccId := 0) (nArgs := 7) (tp := 0#64)
    hLinked rfl le_rfl
    (fun sret xs => abi.pre (regsWithSret7 sret xs))
    (fun _ _ => abi.post {} {})
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hxs
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hxs
  dsimp only [abi, libcruxHmacSha256Spec, regsWithSret7]
  ipm enter as [hctx, [pure hpre, hsret, hkey, hdata, hheap]]
  rcases hpre with ⟨halg, hx1, hx2, hk32, hk_bnd, hx3, hx4, hd32, hd_bnd, htag, hsret_eq, hsret_al, hsret_bnd, hphys, hslots⟩
  subst hx1; subst hx3; subst hsret_eq
  have hctx_hmac : ctx ⊢ LibcruxHmacCtx pl := hhmac
  ipm have [_, hc80_ro, hc90_ro, _] consuming hctx by
    Entails.trans hctx_hmac (by unfold LibcruxHmacCtx; exact Entails.rfl)
  ipm have hc80 consuming hc80_ro by roData_cst16 libcrux_hmac_cst16_off80Atom pl
  ipm have hc90 consuming hc90_ro by roData_cst16 libcrux_hmac_cst16_off90Atom pl
  ipm exit
  let H : HmacCtx onExit pl := {
    heap, block, sretPtr := sret, keyPtr := x1, dataPtr := x3, x5, x6, dqKey, dqData, key, data, tagOpt,
    maxReq, physAvail, slotsAvail, callocStack, mallocStack, freeStack, hmax64, hphys, hslots, htag
  }
  apply ProofLib.Core.V5.wpProgCall_enter (A := arm64V4Arch) (P := hmacProg) (mf := hmacMidFn) rfl rfl
  intro ab _
  dsimp only [hmacMidFn, List.map]
  conv_lhs => rw [hmac_l2_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  ipm enter as [[_, [[[[hsret, hkey], hdata], hheap], hc80], hc90], [pure hab0, hab]]
  ipm exit
  have hx2_eq : x2 = BitVec.ofNat 64 key.length := BitVec.eq_of_toNat_eq (by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hx4_eq : x4 = BitVec.ofNat 64 data.length := BitVec.eq_of_toNat_eq (by rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  subst hx2_eq; subst hx4_eq
  unfold ProofLib.V4.wpFnTerm
  wp_erased_enter_l2
  prog_steps_block
  have halg_true : (BitVec.truncate 32 x0 &&& 255#32 == 0#32) = true := by
    have : BitVec.truncate 32 x0 &&& 255#32 = 0#32 := by bv_solve
    rw [this]; rfl
  rw [halg_true]; simp only [↓reduceIte]
  wp_erased_enter_l2
  prog_steps_block
  rw [bv_lsr32_of_lt32 hk32]
  have hkn_lsb : (((512#64 ||| BitVec.ofNat 64 key.length <<< 32) &&& 1#64) != 0#64) = false := by
    have : (512#64 ||| BitVec.ofNat 64 key.length <<< 32) &&& 1#64 = 0#64 := by bv_solve
    rw [this]; rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hkn_lsb]
  wp_erased_enter_l2
  prog_steps_block
  rw [bv_lsr32_of_lt32 hd32]
  have hdn_lsb : (((BitVec.ofNat 64 data.length <<< 32) &&& 1#64) != 0#64) = false := by
    have : (BitVec.ofNat 64 data.length <<< 32) &&& 1#64 = 0#64 := by bv_solve
    rw [this]; rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdn_lsb]
  wp_erased_enter_l2
  -- Reclaim the 32 zeroed stack bytes back into `ptsToUninit (ab 0) 128`
  have hab_merge :
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 16#64 + 16#64) (128 - 16 - 16)) = ptsToUninit (ab 0) 128 := by
    rw [show ab 0 + 16#64 + 16#64 = ab 0 + BitVec.ofNat 64 32 by bv_solve,
        show (128 - 16 - 16 : Nat) = 96 from rfl,
        ← AtomSep.sepConj_assoc,
        ptsToUninit_merge_off (ab 0) 16 16 (by decide),
        ptsToUninit_merge_off (ab 0) 32 96 (by decide)]
  ipm enter as [hz16, hu96, hz0, _, [[[[[hsret, hkey], hdata], hheap], hc80], hc90], _]
  ipm update hu0 consuming hz0 by AtomSep.IPM.ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)
  ipm update hu16 consuming hz16 by AtomSep.IPM.ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)
  ipm have hab128 consuming [hu0, hu16, hu96] by Entails.of_eq hab_merge
  ipm exit
  -- 1. rust_no_alloc_shim
  prog_ext_call! H.ext_shim => _
  prog_steps_block
  -- 2. rust_alloc_zeroed(64, 1) -> keyBufPtr
  prog_ext_call H.ext_alloc_zeroed with
    (ptsTo (pl.atomAddr libcrux_hmac_cst16_off80AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) ∗
      ptsTo (pl.atomAddr libcrux_hmac_cst16_off90AtomId) .discarded
        (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) ∗
      ptsToUninit (ab 0) 128 ∗ ptsToUninit sret 24 ∗ ptsTo x1 dqKey key ∗ ptsTo x3 dqData data)
  · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocZeroedSpec, regsWithGprs]
    ipm enter as [_, _, [[[[[hsret, hkey], hdata], hheap], hc80], hc90], hab128]
    ipm goal split left [hheap]
    · ipm goal split
      · refine ⟨by decide, hmax64, by decide, by decide, ?_, ?_⟩
        · dsimp only [H, hmacPhysCost] at hphys ⊢; rw [show (64#64).toNat = 64 from rfl]; omega
        · dsimp only [H, hmacSlotsCost] at hslots ⊢; rw [show (64#64).toNat = 64 from rfl]; omega
      · ipm frame!
    · ipm frame!
  intro rs
  rcases rs with _ | ⟨r0, rs'⟩
  · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as [pure hfalse, _]; exact hfalse.elim
  · cases r0 with
    | int w keyBufPtr =>
      cases w with
      | w64 =>
        rcases rs' with _ | ⟨_, _⟩
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, rdlAllocZeroedSpec, regsWithGprs]
          ipm enter as [[pure hkbuf, hkbufPts, hbk, hheap], hrest]
          rcases hkbuf with ⟨hk_nz, _, _, hkbuf_bnd⟩
          rw [show (64#64).toNat = 64 from rfl] at hkbuf_bnd
          ipm exit
          rw [show (64#64).toNat = 64 from rfl]
          prog_steps_block
          rw [beq_eq_false_iff_ne.mpr hk_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (hmac_blk11_ok H ab hab0 hk32 hk_bnd hd32 hd_bnd keyBufPtr hk_nz hkbuf_bnd)
          ipm enter; ipm frame!
        · dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm enter as [pure hfalse, _]; exact hfalse.elim
      | _ =>
        dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm enter as [pure hfalse, _]; exact hfalse.elim
    | _ =>
      dsimp only [gprV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [pure hfalse, _]; exact hfalse.elim
theorem libcrux_hmac_sha256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  rw [← hpl.sym_libcrux_hmac]
  exact libcrux_hmac_sha256_sym_ok heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack mallocStack freeStack hmax64 hpl hhmac
    hmemcpy_code hsym_memcpy hshim halloc_zeroed halloc hdealloc



section RuntimeOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
  (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
  (maxReq physAvail slotsAvail callocStack : Nat) (hmax64 : 64 ≤ maxReq)
  (hpl : LibcruxHmacPlacement pl) (hrpl : RuntimePlacement pl)
  (hhmac : ctx ⊢ LibcruxHmacCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
    (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
include maxReq hmax64 hpl hrpl hhmac hrctx hm hcalloc

theorem libcrux_hmac_sha256_in_runtime_ctx :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) :=
  libcrux_hmac_sha256_sym_ok m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed hmax64 hpl hhmac
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy
    (rust_no_alloc_shim_in_runtime_ctx hrpl hrctx)
    (rust_alloc_zeroed_in_runtime_ctx m.Heap m.Block maxReq physAvail slotsAvail callocStack hrpl hrctx hcalloc)
    (fun p s => rust_alloc_in_runtime_ctx m p s hrpl hrctx hm)
    (fun ptr req p s => rust_dealloc_block_in_runtime_ctx m ptr req p s hrpl hrctx hm)

theorem libcrux_hmac_sha256_vec_in_runtime_ctx :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256VecSpec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) := by
  have hbase := libcrux_hmac_sha256_in_runtime_ctx m sretPtr keyPtr dqKey key dataPtr dqData data
    tagOpt maxReq physAvail slotsAvail callocStack hmax64 hpl hrpl hhmac hrctx hm hcalloc
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hok := hbase rb0 (hmacStackNeed callocStack m.mallocStackNeed m.freeStackNeed) hsp0 (Nat.le_refl _)
  apply Reaches.bupd_post
  refine Reaches.conseq (by dsimp only [libcruxHmacSha256VecSpec]; exact Entails.rfl) ?_ hok; intro pc'
  dsimp only [libcruxHmacSha256Spec, libcruxHmacSha256VecSpec]
  have hout_le : hmacTagOutLen tagOpt ≤ 32 := hmacTagOutLen_le_32 tagOpt
  have htag_len : (hmacWith sha256CompressState key data).length = 32 :=
    hmacWith_length sha256CompressState key data
  ipm enter as [pure hpc, ⟨pure rb', pure hcs, hregs, hstk, pure outPtr, pure hout, hs0, hs8, hs16, htagBuf, hbout, hkey, hdata, hheap⟩]
  ipm have [htagPre, htagTail] consuming htagBuf by
    Entails.of_eq (ptsTo_take_drop_eq outPtr .full (hmacWith sha256CompressState key data)
      (k := hmacTagOutLen tagOpt) (by omega) (by omega))
  ipm update htagUninit consuming htagTail by
    AtomSep.IPM.ptsTo_reclaim_len (32 - hmacTagOutLen tagOpt) (by rw [List.length_drop, htag_len])
  ipm update intro
  ipm goal split; · exact hpc
  ipm goal exists rb'; ipm goal split; · exact hcs
  ipm frame!; ipm goal exists outPtr; ipm goal split; · exact hout
  ipm frame!

end RuntimeOk

end LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac
