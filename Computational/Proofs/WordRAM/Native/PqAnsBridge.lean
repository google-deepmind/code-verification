/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc, pbLay, ptagLay, and ptagK appear in statements
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import ndesSlopeTD appears in statements
public import Computational.Proofs.WordRAM.Compile.PqQueryInst  -- proof-setup: allow-public-import FirstMsgPTag, AuthPTag, and the 6 PQ interfaces appear in statements
public import Computational.Specifications.Pqxdh.Security.NativeCodecs  -- proof-setup: allow-public-import trusted PQXDH BitCodec instances appear in statements

/-!
# Native answer-layout bit bridges and `ndes_desFOKN'` assembly for PQXDH

**Not trusted.**

Extends `PqLay` from the 11 handshake `PTag`s to `msgKeysT`, the 8 first-message primitive tags
(`FirstMsgPTag`), the combined 19-tag `AuthPTag`, and all six PQXDH reduction interfaces
(`pqPrimIface`, `pqSigAndDdhIface`, `pqAuthPrimIface`, `pqAuthSigAndDdhIface`, `pqPrfMkIface`,
`pqPrfHmacIface`), then wires them through `DesCost.ndes_desFOKN'` and `QueryGN`:

1. **Base encoder & generic `layNoNat` properties (§0)**:
   * `sEnc_eq_aEnc`: `MacroWord.Ser.sEnc (S := pqAtomicSig) = aEnc 0 Empty` definitionally (`rfl`).
   * `valFitsW_of_layNoNat`: on any `Nat`/list/tag-free layout (`layNoNat L = true`), any value
     whose `layEnc` length fits in `w` bits automatically satisfies `ValFitsW w enc t v`.
   * `layEnc_length_le_wordCodec`: on any `layNoNat` layout (`0 < w`), `(layEnc sEnc L v).length`
     is bounded by the word-codec bit length `(@BitCodec.encode _ (t.wordCodec w) v).length`,
     immediately lifting per-tag word-codec answer bounds (`PqPrimAnsBg`, `PqAuthAnsBg`) to native
     answer bits.
2. **Layouts, `ansFwd` inverses, and `layEnc = NativeCodecs` bridges (§1–§3)**:
   * `msgKeysLay`, `fmTagLay` (`fmTagK`), `authPTagLay` (`authPTagK`), and per-interface codomain
     layouts (`pqPrimCodLay`, `pqSigDdhCodLay`, `pqAuthPrimCodLay`, `pqAuthSigDdhCodLay`,
     `pqPrfMkCodLay`, `pqPrfHmacCodLay`), all with `layWB = 0` (`LayW w` unconditional), `LayOK`
     unconditional, `layNoNat = true`, and `layK ≤ 535` (`ndesTD L w n ≤ 536 * (n + 1) + w + 16`).
   * Explicit two-sided answer inverses (`ptagAnsFwd`, `fmTagAnsFwd`, `authPTagAnsFwd`) and exact
     bit-level equalities with `SignalPqxdh.NativeCodecs`.
3. **Native query/answer sigma prefix splits (§4)**:
   * `primSpec_sigma_split`, `sigAndDdh_sigma_split`, `primSigDdh_sigma_split`,
     `primPrfMk_sigma_split`, `primPrfHmac_sigma_split`: `encode ⟨q, a⟩ = encode q ++ ansEnc q a`
     on all four native assumption wire specs.
4. **Uniform `PqIfaceAnsBridge` + closed `DesFOKN` & `QueryGN` assembly (§5–§6)**:
   * Register side-condition proofs (`nwRegs_regC_regQ`, `regX_ne_regHp`, `keep_regFp`).
   * `PqIfaceAnsBridge`: packages `codLay`, `toQ`, `emb`, `ansBack`, `ansFwd`, `ansEnc`, target
     compatibility (`enc_eq`, `dec_heq`), closed `DesFOKN` (`desFOKN`, `desFOKN_of_fits`) via
     `DesCost.ndes_desFOKN'`, `pqLenGuardBlk` `AGuardOK`, and `QueryGN` `PrimOKC` corollaries,
     instantiated for all six PQXDH reduction interfaces.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits wordsFor packBits)
open ReductionDsl (Sig Ty Ops Comp Iface SigCodec pqAtomicSig PTag drKeyOfV pqPrimIface
  pqSigAndDdhIface)
open SignalPqxdh (Bytes MessageKeys PrimBaseSpec primSpec
  sigOracleSpec gapDhOracleSpec sigAndDdhSpec prfMsgKeysSpec prfHmacSpec)
open SignalPqxdh.NativeCodecs (instBitCodecMessageKeys instBitCodecPrimQuery
  instBitCodecPrimAnswer instBitCodecPrimSigma instBitCodecSigQuery instBitCodecSigSigma
  instBitCodecDdhSigma instBitCodecPrfMsgKeysQuery instBitCodecPrfMsgKeysSigma
  instBitCodecPrfHmacQuery instBitCodecPrfHmacSigma)
open SignalPqxdh.Costed (msgKeysT msgKeysV msgKeysOfV FirstMsgPTag AuthPTag pqAuthPrimIface
  pqAuthChalIface sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle pqAuthSigAndDdhIface pqPrfMkIface
  pqPrfHmacIface)

namespace Computational.Proofs.WordRAM.Native.PqAnsBridge

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp AnsPred ValFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rC rONE rZ rWR fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN queryPrimOKN_suf)
open Computational.Proofs.WordRAM.DslWordCodecProofs (encode_length le_wordsFor_mul packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwCode)
open Computational.Proofs.WordRAM.Native.DesCost (layK layWB layW_of_le)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay laySlope layConst ndesSlopeTD
  ndesSlopeTD_mono ndes_desFOKN_slope)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay pb_aEnc pb_layOK layOK_opt_all
  layEnc_opt_codec ptagLay ptagK ptagLay_layK ptagLay_layWB ptagLay_layOK ptagLay_layEnc
  ptagLay_layEnc_hkdf)

/-! ## 0. Base-encoder bridge and generic `layNoNat` properties -/

/-- `MacroWord.Ser.sEnc` on `pqAtomicSig` is definitionally `PqLay.aEnc 0 Empty`. -/
theorem sEnc_eq_aEnc : (sEnc (S := pqAtomicSig)) = aEnc 0 Empty := rfl

theorem pbLay_layEnc (w : ℕ+) (x : List UInt8) :
    layEnc (aEnc 0 Empty) (pbLay (ℓ := 0) (Pt := Empty) w) x =
      (inferInstance : BitCodec Bytes).encode x := by simp only [pbLay, layEnc, pb_aEnc]

theorem pbLay_layK (w : ℕ+) : layK (pbLay (ℓ := 0) (Pt := Empty) w) = 147 := rfl

theorem bool_layOK {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (v : Bool) :
    LayOK enc (Lay.bool (S := S)) v := by simp only [LayOK]

theorem bool_layEnc {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (a : Bool) :
    layEnc enc (Lay.bool (S := S)) a = (inferInstance : BitCodec Bool).encode a := by
  simp only [layEnc]; rfl

/-- Layouts built solely from `.unit`, `.bool`, `.base`, `.opt`, `.prod`, and `.sum`. -/
@[expose] def layNoNat {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit => true
  | _, .bool => true
  | _, .base _ _ => true
  | _, .opt L => layNoNat L
  | _, .prod L M => layNoNat L && layNoNat M
  | _, .sum L M => layNoNat L && layNoNat M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

theorem valFitsW_of_layNoNat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .opt _, _, none, _ => trivial
  | _, .base _ _, _, _, hf => by simpa only [layEnc, ValFitsW] using hf
  | _, .opt L, h, some a, hf => valFitsW_of_layNoNat L h a (fits_mono hf (by simp [layEnc]))
  | _, .prod L M, h, v, hf =>
      ⟨valFitsW_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 v.1 (fits_mono hf (by simp [layEnc])),
       valFitsW_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 v.2 (fits_mono hf (by simp [layEnc]))⟩
  | _, .sum L _, h, .inl a, hf => valFitsW_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 a (fits_mono hf (by simp [layEnc]))
  | _, .sum _ M, h, .inr b, hf => valFitsW_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 b (fits_mono hf (by simp [layEnc]))
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ => Bool.noConfusion h

theorem noListLay_of_layNoNat {S : Sig} : ∀ {t : Ty S} (L : Lay t), layNoNat L = true → NoListLay L = true
  | _, .unit, _ | _, .bool, _ | _, .base _ _, _ => rfl
  | _, .opt L, h => noListLay_of_layNoNat L h
  | _, .prod L M, h | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; simp [NoListLay, noListLay_of_layNoNat L h1, noListLay_of_layNoNat M h2]
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

theorem laySlope_le_65_of_layNoNat {S : Sig} : ∀ {t : Ty S} (L : Lay t), layNoNat L = true → laySlope L ≤ 65
  | _, .unit, _ | _, .bool, _ | _, .base _ _, _ => by simp [laySlope]
  | _, .opt L, h => laySlope_le_65_of_layNoNat L h
  | _, .prod L M, h | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      exact Nat.max_le.2 ⟨laySlope_le_65_of_layNoNat L h1, laySlope_le_65_of_layNoNat M h2⟩
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

theorem layConst_le_layK_of_layNoNat {S : Sig} : ∀ {t : Ty S} (L : Lay t), layNoNat L = true → layConst L ≤ layK L
  | _, .unit, _ | _, .bool, _ | _, .base _ _, _ => le_rfl
  | _, .opt L, h => Nat.add_le_add_right (layConst_le_layK_of_layNoNat L h) 35
  | _, .prod L M, h | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have := layConst_le_layK_of_layNoNat L h1; have := layConst_le_layK_of_layNoNat M h2
      simp only [layConst, layK]; omega
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

theorem layEnc_length_le_wordEnc_mul {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      (layEnc sEnc L v).length ≤ (t.wordEnc w v).length * w
  | _, .unit, _, _ => by simp [layEnc, ReductionDsl.Ty.wordEnc]
  | _, .bool, _, _ | _, .opt _, _, none => by simp [layEnc, ReductionDsl.Ty.wordEnc]; omega
  | _, .base b _, _, v => by
      have := le_wordsFor_mul hw ((SigCodec.codec b).encode v).length
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw, Nat.add_mul, Nat.one_mul, layEnc, sEnc]; omega
  | _, .opt L, h, some a => by have := layEnc_length_le_wordEnc_mul hw L h a; simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .prod L M, h, v => by
      have := layEnc_length_le_wordEnc_mul hw L (Bool.and_eq_true_iff.1 h).1 v.1
      have := layEnc_length_le_wordEnc_mul hw M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_append, Nat.add_mul]; omega
  | _, .sum L _, h, .inl a => by have := layEnc_length_le_wordEnc_mul hw L (Bool.and_eq_true_iff.1 h).1 a; simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .sum _ M, h, .inr b => by have := layEnc_length_le_wordEnc_mul hw M (Bool.and_eq_true_iff.1 h).2 b; simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ => Bool.noConfusion h

theorem layEnc_length_le_wordCodec {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hno : layNoNat L = true) (v : t.denote) :
    (layEnc sEnc L v).length ≤ (@BitCodec.encode _ (t.wordCodec w) v).length := by
  rw [encode_length w t v, Nat.max_eq_left hw]; exact layEnc_length_le_wordEnc_mul hw L hno v

/-! ## 1. `PTag`, `msgKeysT`, `FirstMsgPTag`, and `AuthPTag` layouts -/

theorem ptagLay_noNat (t : PTag) : layNoNat (ptagLay (ℓ := 0) (Pt := Empty) t) = true := by cases t <;> rfl
theorem ptagK_le (t : PTag) : ptagK t ≤ 535 := by cases t <;> simp [ptagK]

/-- Native layout of 80-byte `MessageKeys` (`msgKeysT = PB 32 × PB 32 × PB 16`). -/
@[expose] def msgKeysLay : Lay (S := pqAtomicSig) msgKeysT :=
  .prod (pbLay 32) (.prod (pbLay 32) (pbLay 16))

theorem msgKeysLay_layOK (v : msgKeysT.denote) : LayOK (aEnc 0 Empty) msgKeysLay v := by
  simp only [msgKeysLay, LayOK]; exact ⟨pb_layOK 32 v.1, pb_layOK 32 v.2.1, pb_layOK 16 v.2.2⟩

theorem msgKeysLay_layEnc (k : MessageKeys) :
    layEnc (aEnc 0 Empty) msgKeysLay (msgKeysV k) = instBitCodecMessageKeys.encode k := by
  simp only [msgKeysLay, layEnc, msgKeysV, pbLay_layEnc]
  change BitCodec.encode k.cipherKey ++ (BitCodec.encode k.macKey ++ BitCodec.encode k.iv) =
    (BitCodec.encode k.cipherKey ++ BitCodec.encode k.macKey) ++ BitCodec.encode k.iv
  rw [List.append_assoc]

/-- Native layout of the answer type of each first-message primitive tag `t : FirstMsgPTag`. -/
@[expose] def fmTagLay : (t : FirstMsgPTag) → Lay t.cod
  | .rootCreateChain => .prod (pbLay 32) (pbLay 32)
  | .chainKdfSeed => pbLay 32
  | .chainKdfNext => pbLay 32
  | .spqrInitSend p c => .opt (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))
  | .spqrInitRecv p _ => .opt (.prod (pbLay p) (.opt (pbLay 32)))
  | .deriveMsgKeys _ => msgKeysLay
  | .aeadEnc _ _ c => pbLay c
  | .aeadDec _ _ m => .opt (pbLay m)

/-- Closed cost constant `layK (fmTagLay t)`. -/
@[expose] def fmTagK : FirstMsgPTag → Nat
  | .rootCreateChain => 306
  | .chainKdfSeed | .chainKdfNext | .aeadEnc _ _ _ => 147
  | .spqrInitSend _ _ => 535
  | .spqrInitRecv _ _ => 376
  | .deriveMsgKeys _ => 465
  | .aeadDec _ _ _ => 182

theorem fmTagLay_layK (t : FirstMsgPTag) : layK (fmTagLay t) = fmTagK t := by cases t <;> rfl
theorem fmTagK_le (t : FirstMsgPTag) : fmTagK t ≤ 535 := by cases t <;> simp [fmTagK]
theorem fmTagLay_layWB (t : FirstMsgPTag) : layWB (fmTagLay t) = 0 := by cases t <;> rfl
theorem fmTagLay_noNat (t : FirstMsgPTag) : layNoNat (fmTagLay t) = true := by cases t <;> rfl

theorem fmTagLay_layOK (t : FirstMsgPTag) (v : t.cod.denote) :
    LayOK (aEnc 0 Empty) (fmTagLay t) v := by
  cases t with
  | rootCreateChain => simp only [fmTagLay, LayOK]; exact ⟨pb_layOK 32 v.1, pb_layOK 32 v.2⟩
  | chainKdfSeed | chainKdfNext => exact pb_layOK 32 v
  | aeadEnc _ _ c => exact pb_layOK c v
  | spqrInitSend p c =>
      exact layOK_opt_all (aEnc 0 Empty) (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))
        (fun a => by simp only [LayOK]; exact ⟨pb_layOK p a.1, layOK_opt_all _ _ (pb_layOK 32) a.2.1, pb_layOK c a.2.2⟩) v
  | spqrInitRecv p _ =>
      exact layOK_opt_all (aEnc 0 Empty) (.prod (pbLay p) (.opt (pbLay 32)))
        (fun a => by simp only [LayOK]; exact ⟨pb_layOK p a.1, layOK_opt_all _ _ (pb_layOK 32) a.2⟩) v
  | deriveMsgKeys _ => exact msgKeysLay_layOK v
  | aeadDec _ _ m => exact layOK_opt_all _ _ (pb_layOK m) v

/-- Native layout of the answer type of each `AuthPTag` (`PTag ⊕ FirstMsgPTag`). -/
@[expose] def authPTagLay : (t : AuthPTag) → Lay t.cod
  | .inl t => ptagLay (ℓ := 0) (Pt := Empty) t
  | .inr t => fmTagLay t

/-- Closed cost constant `layK (authPTagLay t)`. -/
@[expose] def authPTagK : AuthPTag → Nat | .inl t => ptagK t | .inr t => fmTagK t

theorem authPTagLay_layK : ∀ t, layK (authPTagLay t) = authPTagK t
  | .inl t => ptagLay_layK t | .inr t => fmTagLay_layK t
theorem authPTagK_le : ∀ t, authPTagK t ≤ 535
  | .inl t => ptagK_le t | .inr t => fmTagK_le t
theorem authPTagLay_layWB : ∀ t, layWB (authPTagLay t) = 0
  | .inl t => ptagLay_layWB t | .inr t => fmTagLay_layWB t
theorem authPTagLay_noNat : ∀ t, layNoNat (authPTagLay t) = true
  | .inl t => ptagLay_noNat t | .inr t => fmTagLay_noNat t
theorem authPTagLay_layOK : ∀ t v, LayOK (aEnc 0 Empty) (authPTagLay t) v
  | .inl t, v => ptagLay_layOK t v | .inr t, v => fmTagLay_layOK t v

/-! ## 2. Answer inverses (`ansFwd`) and `layEnc = instBitCodecPrimAnswer` bridges -/

/-- Two-sided inverse of `PTag.dec` on `pqAtomicSig`. -/
@[expose] def ptagAnsFwd :
    (t : PTag) → (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) →
      (t.cod (ℓ := 0) (Pt := Empty)).denote → primSpec (t.enc (ℓ := 0) (Pt := Empty) x)
  | .x25519, _, r => r
  | .x25519Base, _, r => r
  | .isCanonical, _, r => r
  | .pow8, _, r => r
  | .sigPkGen, _, r => r
  | .sigSign _, _, r => r
  | .sigVerify _, _, r => r
  | .kemKeyGen, _, r => r
  | .kemEncaps, _, r => r
  | .kemDecaps, _, r => r
  | .hkdfDerive96 _, _, r => drKeyOfV r

theorem ptag_dec_ansFwd (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote)
    (y : (t.cod (ℓ := 0) (Pt := Empty)).denote) :
    t.dec (ℓ := 0) (Pt := Empty) x (ptagAnsFwd t x y) = y := by
  cases t with | hkdfDerive96 _ => rcases y with ⟨_, _, _⟩; rfl | _ => rfl

theorem ptag_ansFwd_dec (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote)
    (a : primSpec (t.enc (ℓ := 0) (Pt := Empty) x)) :
    ptagAnsFwd t x (t.dec (ℓ := 0) (Pt := Empty) x a) = a := by
  cases t with | hkdfDerive96 _ => cases a; rfl | _ => rfl

/-- **`layEnc` of `ptagLay t` on a decoded `primSpec` answer equals `instBitCodecPrimAnswer`.** -/
theorem ptagLay_layEnc_primAnswer (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote)
    (a : primSpec (t.enc (ℓ := 0) (Pt := Empty) x)) :
    layEnc (aEnc 0 Empty) (ptagLay t) (t.dec (ℓ := 0) (Pt := Empty) x a) =
      (instBitCodecPrimAnswer (t.enc (ℓ := 0) (Pt := Empty) x)).encode a := by
  cases t with
  | x25519 => rcases x with ⟨_, _⟩; exact ptagLay_layEnc .x25519 a
  | x25519Base => exact ptagLay_layEnc .x25519Base a
  | isCanonical => exact ptagLay_layEnc .isCanonical a
  | pow8 => exact ptagLay_layEnc .pow8 a
  | sigPkGen => exact ptagLay_layEnc .sigPkGen a
  | sigSign m => rcases x with ⟨_, _, _⟩; exact ptagLay_layEnc (.sigSign m) a
  | sigVerify m => rcases x with ⟨_, _, _⟩; exact ptagLay_layEnc (.sigVerify m) a
  | kemKeyGen => exact ptagLay_layEnc .kemKeyGen a
  | kemEncaps => rcases x with ⟨_, _⟩; exact ptagLay_layEnc .kemEncaps a
  | kemDecaps => rcases x with ⟨_, _⟩; exact ptagLay_layEnc .kemDecaps a
  | hkdfDerive96 w => cases a with | mk rk ck pk => exact ptagLay_layEnc_hkdf w rk ck pk

/-- Two-sided inverse of `FirstMsgPTag.dec`. -/
@[expose] def fmTagAnsFwd :
    (t : FirstMsgPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
  | .rootCreateChain, _, r => r
  | .chainKdfSeed, _, r => r
  | .chainKdfNext, _, r => r
  | .spqrInitSend _ _, _, r => r
  | .spqrInitRecv _ _, _, r => r
  | .deriveMsgKeys _, _, r => msgKeysOfV r
  | .aeadEnc _ _ _, _, r => r
  | .aeadDec _ _ _, _, r => r

theorem fmTag_dec_ansFwd (t : FirstMsgPTag) (x : t.dom.denote) (y : t.cod.denote) :
    t.dec x (fmTagAnsFwd t x y) = y := by
  cases t with | deriveMsgKeys _ => rcases y with ⟨_, _, _⟩; rfl | _ => rfl

theorem fmTag_ansFwd_dec (t : FirstMsgPTag) (x : t.dom.denote) (a : primSpec (t.enc x)) :
    fmTagAnsFwd t x (t.dec x a) = a := by
  cases t with | deriveMsgKeys _ => cases a; rfl | _ => rfl

/-- **`layEnc` of `fmTagLay t` on a decoded `primSpec` answer equals `instBitCodecPrimAnswer`.** -/
theorem fmTagLay_layEnc_primAnswer (t : FirstMsgPTag) (x : t.dom.denote)
    (a : primSpec (t.enc x)) :
    layEnc (aEnc 0 Empty) (fmTagLay t) (t.dec x a) =
      (instBitCodecPrimAnswer (t.enc x)).encode a := by
  cases t with
  | rootCreateChain =>
      rcases x with ⟨_, _⟩; rcases a with ⟨_, _⟩
      simp only [fmTagLay, FirstMsgPTag.dec, FirstMsgPTag.enc, layEnc, pbLay_layEnc]; rfl
  | chainKdfSeed | chainKdfNext => exact pbLay_layEnc 32 a
  | spqrInitSend p c =>
      rcases x with ⟨_, _⟩
      exact layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))
        (inferInstance : BitCodec (Bytes × Option Bytes × Bytes)) (fun ⟨_, u2, _⟩ => by
          simp only [layEnc, pbLay_layEnc, layEnc_opt_codec (aEnc 0 Empty) (pbLay 32)
            (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2]; rfl) a
  | spqrInitRecv p _ =>
      rcases x with ⟨_, _⟩
      exact layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p) (.opt (pbLay 32)))
        (inferInstance : BitCodec (Bytes × Option Bytes)) (fun ⟨_, u2⟩ => by
          simp only [layEnc, pbLay_layEnc, layEnc_opt_codec (aEnc 0 Empty) (pbLay 32)
            (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2]; rfl) a
  | deriveMsgKeys _ => rcases x with ⟨_, _⟩; exact msgKeysLay_layEnc a
  | aeadEnc _ _ c => rcases x with ⟨_, _, _⟩; exact pbLay_layEnc c a
  | aeadDec _ _ m =>
      rcases x with ⟨_, _, _⟩
      exact layEnc_opt_codec (aEnc 0 Empty) (pbLay m) (inferInstance : BitCodec Bytes) (pbLay_layEnc m) a

/-- Two-sided inverse of `AuthPTag.dec`. -/
@[expose] def authPTagAnsFwd :
    (t : AuthPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
  | .inl t => ptagAnsFwd t | .inr t => fmTagAnsFwd t

theorem authPTag_dec_ansFwd : ∀ (t : AuthPTag) x y, t.dec x (authPTagAnsFwd t x y) = y
  | .inl t, x, y => ptag_dec_ansFwd t x y | .inr t, x, y => fmTag_dec_ansFwd t x y
theorem authPTag_ansFwd_dec : ∀ (t : AuthPTag) x a, authPTagAnsFwd t x (t.dec x a) = a
  | .inl t, x, a => ptag_ansFwd_dec t x a | .inr t, x, a => fmTag_ansFwd_dec t x a
theorem authPTagLay_layEnc_primAnswer : ∀ (t : AuthPTag) x a,
    layEnc (aEnc 0 Empty) (authPTagLay t) (t.dec x a) = (instBitCodecPrimAnswer (t.enc x)).encode a
  | .inl t, x, a => ptagLay_layEnc_primAnswer t x a
  | .inr t, x, a => fmTagLay_layEnc_primAnswer t x a

/-! ## 3. Interface codomain layouts and native answer encoders -/

/-- Codomain layout of `pqPrimIface`. -/
@[expose] def pqPrimCodLay (t : pqPrimIface.Tag) : Lay (pqPrimIface.cod t) :=
  ptagLay (ℓ := 0) (Pt := Empty) t

/-- Codomain layout of `pqSigAndDdhIface`. -/
@[expose] def pqSigDdhCodLay : (g : pqSigAndDdhIface.Tag) → Lay (pqSigAndDdhIface.cod g)
  | .inl t => ptagLay (ℓ := 0) (Pt := Empty) t
  | .inr (.inl _) => pbLay 64
  | .inr (.inr ()) => .bool

/-- Codomain layout of `pqAuthPrimIface`. -/
@[expose] def pqAuthPrimCodLay (t : pqAuthPrimIface.Tag) : Lay (pqAuthPrimIface.cod t) :=
  authPTagLay t

/-- Codomain layout of `pqAuthSigAndDdhIface`. -/
@[expose] def pqAuthSigDdhCodLay :
    (g : pqAuthSigAndDdhIface.Tag) → Lay (pqAuthSigAndDdhIface.cod g)
  | .inl t => authPTagLay t
  | .inr (.inl _) => pbLay 64
  | .inr (.inr ()) => .bool

/-- Codomain layout of `pqPrfMkIface`. -/
@[expose] def pqPrfMkCodLay : (g : pqPrfMkIface.Tag) → Lay (pqPrfMkIface.cod g)
  | .inl t => authPTagLay t
  | .inr _ => msgKeysLay

/-- Codomain layout of `pqPrfHmacIface`. -/
@[expose] def pqPrfHmacCodLay : (g : pqPrfHmacIface.Tag) → Lay (pqPrfHmacIface.cod g)
  | .inl t => authPTagLay t
  | .inr _ => pbLay 32

/-- Native answer bit encoder on `sigAndDdhSpec = sigOracleSpec + gapDhOracleSpec`. -/
@[expose] def sigDdhAnsEnc : (q : sigAndDdhSpec.Domain) → sigAndDdhSpec.Range q → List Bool
  | .inl _, a => (inferInstance : BitCodec Bytes).encode a
  | .inr _, a => (inferInstance : BitCodec Bool).encode a

/-- Native answer bit encoder on `primSpec`. -/
@[expose] def primAnsEnc (q : primSpec.Domain) (a : primSpec.Range q) : List Bool :=
  (instBitCodecPrimAnswer q).encode a

/-- Native answer bit encoder on `primSpec + sigAndDdhSpec`. -/
@[expose] def primSigDdhAnsEnc :
    (q : (primSpec + sigAndDdhSpec).Domain) → (primSpec + sigAndDdhSpec).Range q → List Bool
  | .inl q, a => primAnsEnc q a
  | .inr q, a => sigDdhAnsEnc q a

/-- Native answer bit encoder on `primSpec + prfMsgKeysSpec`. -/
@[expose] def primPrfMkAnsEnc :
    (q : (primSpec + prfMsgKeysSpec).Domain) → (primSpec + prfMsgKeysSpec).Range q → List Bool
  | .inl q, a => primAnsEnc q a
  | .inr _, a => instBitCodecMessageKeys.encode a

/-- Native answer bit encoder on `primSpec + prfHmacSpec`. -/
@[expose] def primPrfHmacAnsEnc :
    (q : (primSpec + prfHmacSpec).Domain) → (primSpec + prfHmacSpec).Range q → List Bool
  | .inl q, a => primAnsEnc q a
  | .inr _, a => (inferInstance : BitCodec Bytes).encode a

/-! ## 4. Native query/answer sigma prefix splits (`encode ⟨q, a⟩ = encode q ++ ansEnc q a`) -/

theorem primSpec_sigma_split (q : primSpec.Domain) (a : primSpec.Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q') =
      BitCodec.encode q ++ primAnsEnc q a :=
  rfl

theorem sigAndDdh_sigma_split (q : sigAndDdhSpec.Domain) (a : sigAndDdhSpec.Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q' : sigAndDdhSpec.Domain, sigAndDdhSpec.Range q') =
      BitCodec.encode q ++ sigDdhAnsEnc q a := by rcases q with _ | _ <;> rfl

theorem primSigDdh_sigma_split (q : (primSpec + sigAndDdhSpec).Domain)
    (a : (primSpec + sigAndDdhSpec).Range q) :
    BitCodec.encode
        (⟨q, a⟩ : Σ q' : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q') =
      BitCodec.encode q ++ primSigDdhAnsEnc q a := by rcases q with _ | (_ | _) <;> rfl

theorem primPrfMk_sigma_split (q : (primSpec + prfMsgKeysSpec).Domain)
    (a : (primSpec + prfMsgKeysSpec).Range q) :
    BitCodec.encode
        (⟨q, a⟩ : Σ q' : (primSpec + prfMsgKeysSpec).Domain, (primSpec + prfMsgKeysSpec).Range q') =
      BitCodec.encode q ++ primPrfMkAnsEnc q a := by rcases q with _ | _ <;> rfl

theorem primPrfHmac_sigma_split (q : (primSpec + prfHmacSpec).Domain)
    (a : (primSpec + prfHmacSpec).Range q) :
    BitCodec.encode
        (⟨q, a⟩ : Σ q' : (primSpec + prfHmacSpec).Domain, (primSpec + prfHmacSpec).Range q') =
      BitCodec.encode q ++ primPrfHmacAnsEnc q a := by rcases q with _ | _ <;> rfl

/-! ## 5. Register side conditions and closed `ndes_desFOKN'` assembly -/

/-- `regC` (`r4`) and `regQ` (`r14`) satisfy `DesFOKN.NwRegs`. -/
theorem nwRegs_regC_regQ : NwRegs regC regQ :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- `regX` (`r3`) is distinct from `regHp` (`r0`). -/
theorem regX_ne_regHp : regX ≠ regHp := by decide

/-- `(· = regFp)` (`r1`) avoids all `NDesI` scratch and setup registers and `regX`. -/
theorem keep_regFp (i : Fin numRegs) (hi : i = regFp) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  subst hi
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Generic closed `DesFOKN` via `DesSlope.ndes_desFOKN_slope`** at
`(regC, regQ, regT, regX, (· = regFp))` for any `layNoNat` layout with `layWB L = 0` and
unconditional `LayOK`. -/
theorem pq_ndes_desFOKN {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) (hw : 0 < w) (hWB : layWB L = 0) (hno : layNoNat L = true)
    (hOK : ∀ v, LayOK enc L v)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat)
    (hc : BlockAt p o
      (nwCode (ndes w enc hw L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w)))
        regC regQ regX o)) :
    DesFOKN (spec := spec) w M enc p o
      (8 + (ndes w enc hw L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w))).len + 1)
      hb regC regQ regT regX (· = regFp) t (ndesSlopeTD L w)
      (fun bs v => bs = layEnc enc L v ∧ ValFitsW w enc t v) :=
  ndes_desFOKN_slope L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w)) (noListLay_of_layNoNat L hno)
    hw M p o hb regC regQ regT regX (· = regFp)
    (fun bs v => bs = layEnc enc L v ∧ ValFitsW w enc t v)
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hvf⟩ => ⟨hbs, hOK v, hvf⟩) hc

/-- **Generic closed `DesFOKN` discharging `ValFitsW` from `Fits w bs.length`** on `layNoNat`
layouts (with tight `ndesSlopeTD L w`). -/
theorem pq_ndes_desFOKN_of_fits {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) (hw : 0 < w) (hWB : layWB L = 0) (hno : layNoNat L = true)
    (hOK : ∀ v, LayOK enc L v)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat)
    (hc : BlockAt p o
      (nwCode (ndes w enc hw L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w)))
        regC regQ regX o)) :
    DesFOKN (spec := spec) w M enc p o
      (8 + (ndes w enc hw L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w))).len + 1)
      hb regC regQ regT regX (· = regFp) t (ndesSlopeTD L w)
      (fun bs v => bs = layEnc enc L v ∧ Fits w bs.length) :=
  ndes_desFOKN_slope L (layW_of_le L (by rw [hWB]; exact Nat.zero_le w)) (noListLay_of_layNoNat L hno)
    hw M p o hb regC regQ regT regX (· = regFp)
    (fun bs v => bs = layEnc enc L v ∧ Fits w bs.length)
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ => ⟨hbs, hOK v, valFitsW_of_layNoNat L hno v (hbs ▸ hf)⟩) hc

/-! ## 6. Uniform `PqIfaceAnsBridge` structure and all 6 PQXDH instances -/

/-- Index injection of `W₁ ⊕ W₂` into `(ℕ ⊕ W₁) ⊕ W₂` (`PrimBaseSpec + W₂`), matching
`RAMBound.unifAssocBridge`. -/
@[expose] def assocEmb {ι₁ ι₂ : Type} : ι₁ ⊕ ι₂ → (ℕ ⊕ ι₁) ⊕ ι₂
  | .inl q => .inl (.inr q)
  | .inr q => .inr q

/-- Uniform native answer-layout, `ansFwd` bijection, target embedding, and pair-split bundle for
a PQXDH reduction interface `I` over native assumption wire spec `W`. -/
structure PqIfaceAnsBridge {ιT ιW : Type} {T : OracleSpec ιT}
    (I : Iface pqAtomicSig T) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] where
  codLay : (g : I.Tag) → Lay (I.cod g)
  toQ : (g : I.Tag) → (I.dom g).denote → W.Domain
  emb : ιW → ιT
  enc_eq : ∀ g x, I.enc g x = emb (toQ g x)
  ansBack : (g : I.Tag) → (x : (I.dom g).denote) → W.Range (toQ g x) → (I.cod g).denote
  dec_heq : ∀ g x, HEq (I.dec g x) (ansBack g x)
  ansFwd : (g : I.Tag) → (x : (I.dom g).denote) → (I.cod g).denote → W.Range (toQ g x)
  ansEnc : (q : W.Domain) → W.Range q → List Bool
  layWB_zero : ∀ g, layWB (codLay g) = 0
  noNat : ∀ g, layNoNat (codLay g) = true
  layK_le : ∀ g, layK (codLay g) ≤ 535
  layOK_all : ∀ g v, LayOK sEnc (codLay g) v
  back_fwd : ∀ g x y, ansBack g x (ansFwd g x y) = y
  fwd_back : ∀ g x a, ansFwd g x (ansBack g x a) = a
  layEnc_ansBack : ∀ g x a, layEnc sEnc (codLay g) (ansBack g x a) = ansEnc (toQ g x) a
  sigma_split : ∀ q a,
    BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') = BitCodec.encode q ++ ansEnc q a

namespace PqIfaceAnsBridge

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  (B : PqIfaceAnsBridge I W)

/-- Unconditional `LayW w` for every tag's codomain layout. -/
theorem layW (w : Nat) (g : I.Tag) : LayW w (B.codLay g) :=
  layW_of_le (B.codLay g) (by rw [B.layWB_zero g]; exact Nat.zero_le w)

/-- `layEnc` of any codomain value `y` equals the native answer encoding of `B.ansFwd g x y`. -/
theorem layEnc_ansFwd (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    layEnc sEnc (B.codLay g) y = B.ansEnc (B.toQ g x) (B.ansFwd g x y) := by
  rw [← B.back_fwd g x y, B.layEnc_ansBack, B.fwd_back]

/-- Native pair encoding of `⟨B.toQ g x, B.ansFwd g x y⟩` splits into query bits `++` `layEnc`. -/
theorem pair_encode_split (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q' : W.Domain, W.Range q') =
      BitCodec.encode (B.toQ g x) ++ layEnc sEnc (B.codLay g) y := by
  rw [B.sigma_split, B.layEnc_ansFwd]

/-- **Exact `67 * n` slope bound on `ndesSlopeTD`** across all `layNoNat` PQXDH codomains
(`laySlope ≤ 65`, `layConst ≤ layK ≤ 535`). -/
theorem ndesSlopeTD_le (w : Nat) (g : I.Tag) (n : Nat) :
    ndesSlopeTD (B.codLay g) w n ≤ 67 * n + w + 555 := by
  unfold ndesSlopeTD
  have hs := laySlope_le_65_of_layNoNat (B.codLay g) (B.noNat g)
  have hc := le_trans (layConst_le_layK_of_layNoNat (B.codLay g) (B.noNat g)) (B.layK_le g)
  have hmul : (laySlope (B.codLay g) + 2) * n ≤ 67 * n := Nat.mul_le_mul_right n (by omega)
  omega

/-- Any per-tag `wordCodec w` bit bound (i.e. `fsWordAg w I Bg g x y`) lifts immediately to the
native answer bit length. -/
theorem layEnc_length_le_of_wordCodec_le {w : Nat} (hw : 0 < w) {k : Nat}
    (g : I.Tag) (y : (I.cod g).denote)
    (hy : (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ k) :
    (layEnc sEnc (B.codLay g) y).length ≤ k :=
  le_trans (layEnc_length_le_wordCodec hw (B.codLay g) (B.noNat g) y) hy

/-- Concrete `nwCode`-wrapped native deserializer block for tag `g` at word size `w`. -/
@[expose] def desCode (w : Nat) (hw : 0 < w) (g : I.Tag) (o : Nat) : List (RAMInstr numRegs) :=
  nwCode (ndes w sEnc hw (B.codLay g) (B.layW w g)) regC regQ regX o

/-- Instruction length of `B.desCode w hw g`. -/
@[expose] def desLen (w : Nat) (hw : 0 < w) (g : I.Tag) : Nat :=
  8 + (ndes w sEnc hw (B.codLay g) (B.layW w g)).len + 1

theorem desCode_length (w : Nat) (hw : 0 < w) (g : I.Tag) (o : Nat) :
    (B.desCode w hw g o).length = B.desLen w hw g :=
  Computational.Proofs.WordRAM.Native.DesFOKN.nwCode_length _ _ _ _ _

/-- **Closed `DesFOKN` instance** for `B.desCode w hw g` (`ValFitsW` input relation). -/
theorem desFOKN {w : Nat} (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (B.desCode w hw g o)) :
    DesFOKN (spec := spec) w M sEnc p o (B.desLen w hw g) hb regC regQ regT regX (· = regFp)
      (I.cod g) (ndesSlopeTD (B.codLay g) w)
      (fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ ValFitsW w sEnc (I.cod g) v) :=
  pq_ndes_desFOKN (B.codLay g) hw (B.layWB_zero g) (B.noNat g) (B.layOK_all g) M p o hb hc

/-- **Closed `DesFOKN` instance** for `B.desCode w hw g` (`Fits w bs.length` input relation —
`ValFitsW` discharged automatically via `valFitsW_of_layNoNat`). -/
theorem desFOKN_of_fits {w : Nat} (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (B.desCode w hw g o)) :
    DesFOKN (spec := spec) w M sEnc p o (B.desLen w hw g) hb regC regQ regT regX (· = regFp)
      (I.cod g) (ndesSlopeTD (B.codLay g) w)
      (fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length) :=
  pq_ndes_desFOKN_of_fits (B.codLay g) hw (B.layWB_zero g) (B.noNat g) (B.layOK_all g)
    M p o hb hc

/-- Native answer-bit cap predicate: the answer's `layEnc` bit length is at most `cap`. -/
@[expose] def nativeAnsA (cap : Nat) : AnsPred I :=
  fun g _ y => (layEnc sEnc (B.codLay g) y).length ≤ cap

theorem nativeAnsA_of_wordCodec_le {w cap : Nat} (hw : 0 < w) {Bg : I.Tag → Nat}
    (hBg : ∀ g, Bg g ≤ cap) {g : I.Tag} {x : (I.dom g).denote} {y : (I.cod g).denote}
    (hy : (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ Bg g) :
    B.nativeAnsA cap g x y :=
  le_trans (B.layEnc_length_le_of_wordCodec_le hw g y hy) (hBg g)

/-- `pqLenGuardBlk cap` satisfies `AGuardOK` for `B.nativeAnsA cap` whenever the compile-wire
pair codec appends `layEnc sEnc (B.codLay g) y` after the query encoding. -/
theorem lenGuard_aGuardOK {w cap : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hsplit : ∀ g x y,
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++
          layEnc sEnc (B.codLay g) y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : Nat}
    (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    AGuardOK w M (B.nativeAnsA cap) p o 5 regQ regC regT (fun _ => 4) :=
  lenGuardOK (fun g _ y => (layEnc sEnc (B.codLay g) y).length)
    (fun _ _ _ => Iff.rfl)
    (fun g x y => by rw [hsplit g x y, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

/-- **Assembled native `PrimOKC` (exact `packBits` serializer form)** for `codeQueryN`. -/
theorem queryPrimOKN_of_ser {O : Ops pqAtomicSig} {w cap : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (hcap : Fits w cap) (g : I.Tag)
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g : I.Tag, (I.dom g).denote) ++
          layEnc sEnc (B.codLay g') y)
    {serC : Nat → List (RAMInstr numRegs)} {lS : Nat} (hlS : ∀ o, (serC o).length = lS)
    {tS : (I.dom g).denote → Nat} {KeepS : Fin numRegs → Prop} (hKS : KeepS regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M sEnc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, [])) :
    PrimOKC (O := O) w M sEnc (B.nativeAnsA cap)
      (codeQueryN serC (pqLenGuardBlk cap) (B.desCode w hw g) lS 5)
      (lS + 5 + B.desLen w hw g + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + cap
        2 * tS x + Lx + 4 + ndesSlopeTD (B.codLay g) w cap + 12) := by
  refine queryPrimOKN_suf (O := O) (Lsuf := fun _ => cap) (KeepD := (· = regFp))
    (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
    hw g hlS (pqLenGuardBlk_length cap)
    (B.desCode_length w hw g) hKS rfl hS hOut hdec
    (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
    (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
    (fun x y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hcap hy⟩, hy, hsplit g x y⟩)
    (fun x y hy => by
      rw [hsplit g x y, List.length_append]
      exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)

end PqIfaceAnsBridge

/-! ### Concrete instances for the 6 PQXDH reduction interfaces -/

/-- 1. `pqPrimIface` over `primSpec` (`KeyInd` `KemShCr`). -/
@[expose] def pqPrimAnsBridge : PqIfaceAnsBridge pqPrimIface primSpec where
  codLay := pqPrimCodLay
  toQ t x := t.enc (ℓ := 0) (Pt := Empty) x
  emb := Sum.inr
  enc_eq _ _ := rfl
  ansBack t x a := t.dec (ℓ := 0) (Pt := Empty) x a
  dec_heq _ _ := HEq.rfl
  ansFwd := ptagAnsFwd
  ansEnc := primAnsEnc
  layWB_zero := ptagLay_layWB
  noNat := ptagLay_noNat
  layK_le t := by simp only [pqPrimCodLay, ptagLay_layK]; exact ptagK_le t
  layOK_all := ptagLay_layOK
  back_fwd := ptag_dec_ansFwd
  fwd_back := ptag_ansFwd_dec
  layEnc_ansBack := ptagLay_layEnc_primAnswer
  sigma_split := primSpec_sigma_split

@[expose] def pqSigDdhToQ :
    (g : pqSigAndDdhIface.Tag) → (pqSigAndDdhIface.dom g).denote →
      (primSpec + sigAndDdhSpec).Domain
  | .inl t, x => .inl (t.enc (ℓ := 0) (Pt := Empty) x)
  | .inr (.inl _), msg => .inr (.inl (.sign msg))
  | .inr (.inr ()), x => .inr (.inr x)

@[expose] def pqSigDdhAnsBack :
    (g : pqSigAndDdhIface.Tag) → (x : (pqSigAndDdhIface.dom g).denote) →
      (primSpec + sigAndDdhSpec).Range (pqSigDdhToQ g x) → (pqSigAndDdhIface.cod g).denote
  | .inl t, x, a => t.dec (ℓ := 0) (Pt := Empty) x a
  | .inr (.inl _), _, a => a
  | .inr (.inr ()), _, a => a

@[expose] def pqSigDdhAnsFwd :
    (g : pqSigAndDdhIface.Tag) → (x : (pqSigAndDdhIface.dom g).denote) →
      (pqSigAndDdhIface.cod g).denote → (primSpec + sigAndDdhSpec).Range (pqSigDdhToQ g x)
  | .inl t, x, y => ptagAnsFwd t x y
  | .inr (.inl _), _, y => y
  | .inr (.inr ()), _, y => y

/-- 2. `pqSigAndDdhIface` over `primSpec + sigAndDdhSpec` (`KeyInd` `GapSigEufCma`, `GapDhWithSign`). -/
@[expose] def pqSigDdhAnsBridge : PqIfaceAnsBridge pqSigAndDdhIface (primSpec + sigAndDdhSpec) where
  codLay := pqSigDdhCodLay; toQ := pqSigDdhToQ; emb := assocEmb
  ansBack := pqSigDdhAnsBack; ansFwd := pqSigDdhAnsFwd; ansEnc := primSigDdhAnsEnc
  enc_eq := by rintro (t | (m | ⟨⟩)) x <;> rfl
  dec_heq := by rintro (t | (m | ⟨⟩)) x <;> rfl
  layWB_zero | .inl t => ptagLay_layWB t | .inr (.inl _) | .inr (.inr ()) => rfl
  noNat | .inl t => ptagLay_noNat t | .inr (.inl _) | .inr (.inr ()) => rfl
  layK_le
    | .inl t => ptagLay_layK t ▸ ptagK_le t
    | .inr (.inl _) => by simp [pqSigDdhCodLay, pbLay_layK]
    | .inr (.inr ()) => by decide
  layOK_all
    | .inl t, v => ptagLay_layOK t v | .inr (.inl _), v => pb_layOK 64 v | .inr (.inr ()), v => bool_layOK v
  back_fwd | .inl t, x, y => ptag_dec_ansFwd t x y | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  fwd_back | .inl t, x, a => ptag_ansFwd_dec t x a | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  layEnc_ansBack
    | .inl t, x, a => ptagLay_layEnc_primAnswer t x a
    | .inr (.inl _), _, a => pbLay_layEnc 64 a
    | .inr (.inr ()), _, a => bool_layEnc a
  sigma_split := primSigDdh_sigma_split

/-- 3. `pqAuthPrimIface` over `primSpec` (`Auth` `KemShCr`, `PrfChainKey`, `AeadIndCpa`). -/
@[expose] def pqAuthPrimAnsBridge : PqIfaceAnsBridge pqAuthPrimIface primSpec where
  codLay := pqAuthPrimCodLay
  toQ t x := t.enc x
  emb := Sum.inr
  enc_eq _ _ := rfl
  ansBack t x a := t.dec x a
  dec_heq _ _ := HEq.rfl
  ansFwd := authPTagAnsFwd
  ansEnc := primAnsEnc
  layWB_zero := authPTagLay_layWB
  noNat := authPTagLay_noNat
  layK_le t := by simp only [pqAuthPrimCodLay, authPTagLay_layK]; exact authPTagK_le t
  layOK_all := authPTagLay_layOK
  back_fwd := authPTag_dec_ansFwd
  fwd_back := authPTag_ansFwd_dec
  layEnc_ansBack := authPTagLay_layEnc_primAnswer
  sigma_split := primSpec_sigma_split

@[expose] def pqAuthSigDdhToQ :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote →
      (primSpec + sigAndDdhSpec).Domain
  | .inl t, x => .inl (t.enc x)
  | .inr c, x => .inr (sigAndDdhOracle.enc c x)

@[expose] def pqAuthSigDdhAnsBack :
    (g : pqAuthSigAndDdhIface.Tag) → (x : (pqAuthSigAndDdhIface.dom g).denote) →
      (primSpec + sigAndDdhSpec).Range (pqAuthSigDdhToQ g x) → (pqAuthSigAndDdhIface.cod g).denote
  | .inl t, x, a => t.dec x a
  | .inr c, x, a => sigAndDdhOracle.dec c x a

@[expose] def pqAuthSigDdhAnsFwd :
    (g : pqAuthSigAndDdhIface.Tag) → (x : (pqAuthSigAndDdhIface.dom g).denote) →
      (pqAuthSigAndDdhIface.cod g).denote → (primSpec + sigAndDdhSpec).Range (pqAuthSigDdhToQ g x)
  | .inl t, x, y => authPTagAnsFwd t x y
  | .inr (.inl _), _, y => y
  | .inr (.inr ()), _, y => y

/-- 4. `pqAuthSigAndDdhIface` over `primSpec + sigAndDdhSpec` (`Auth` `GapSigEufCma`, `GapDhWithSign`). -/
@[expose] def pqAuthSigDdhAnsBridge :
    PqIfaceAnsBridge pqAuthSigAndDdhIface (primSpec + sigAndDdhSpec) where
  codLay := pqAuthSigDdhCodLay; toQ := pqAuthSigDdhToQ; emb := assocEmb
  ansBack := pqAuthSigDdhAnsBack; ansFwd := pqAuthSigDdhAnsFwd; ansEnc := primSigDdhAnsEnc
  enc_eq := by rintro (t | c) x <;> rfl
  dec_heq := by rintro (t | c) x <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr (.inl _) | .inr (.inr ()) => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr (.inl _) | .inr (.inr ()) => rfl
  layK_le
    | .inl t => authPTagLay_layK t ▸ authPTagK_le t
    | .inr (.inl _) => by simp [pqAuthSigDdhCodLay, pbLay, layK, LeafSpec.Frame.size]
    | .inr (.inr ()) => by decide
  layOK_all
    | .inl t, v => authPTagLay_layOK t v | .inr (.inl _), v => pb_layOK 64 v | .inr (.inr ()), v => bool_layOK v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  layEnc_ansBack
    | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a
    | .inr (.inl _), _, a => pbLay_layEnc 64 a
    | .inr (.inr ()), _, a => bool_layEnc a
  sigma_split := primSigDdh_sigma_split

@[expose] def pqPrfMkToQ :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → (primSpec + prfMsgKeysSpec).Domain
  | .inl t, x => .inl (t.enc x)
  | .inr s, x => .inr (msgKeyPrfOracle.enc s x)

@[expose] def pqPrfMkAnsBack :
    (g : pqPrfMkIface.Tag) → (x : (pqPrfMkIface.dom g).denote) →
      (primSpec + prfMsgKeysSpec).Range (pqPrfMkToQ g x) → (pqPrfMkIface.cod g).denote
  | .inl t, x, a => t.dec x a
  | .inr s, x, a => msgKeyPrfOracle.dec s x a

@[expose] def pqPrfMkAnsFwd :
    (g : pqPrfMkIface.Tag) → (x : (pqPrfMkIface.dom g).denote) →
      (pqPrfMkIface.cod g).denote → (primSpec + prfMsgKeysSpec).Range (pqPrfMkToQ g x)
  | .inl t, x, y => authPTagAnsFwd t x y
  | .inr _, _, y => msgKeysOfV y

/-- 5. `pqPrfMkIface` over `primSpec + prfMsgKeysSpec` (`Auth` `PrfMsgKeys`). -/
@[expose] def pqPrfMkAnsBridge : PqIfaceAnsBridge pqPrfMkIface (primSpec + prfMsgKeysSpec) where
  codLay := pqPrfMkCodLay; toQ := pqPrfMkToQ; emb := assocEmb
  ansBack := pqPrfMkAnsBack; ansFwd := pqPrfMkAnsFwd; ansEnc := primPrfMkAnsEnc
  enc_eq := by rintro (t | s) x <;> rfl
  dec_heq := by rintro (t | s) x <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr _ => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr _ => rfl
  layK_le | .inl t => authPTagLay_layK t ▸ authPTagK_le t | .inr _ => by simp [pqPrfMkCodLay, msgKeysLay, pbLay, layK, LeafSpec.Frame.size]
  layOK_all | .inl t, v => authPTagLay_layOK t v | .inr _, v => msgKeysLay_layOK v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr _, _, ⟨_, _, _⟩ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr _, _, ⟨_, _, _⟩ => rfl
  layEnc_ansBack | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a | .inr _, _, a => msgKeysLay_layEnc a
  sigma_split := primPrfMk_sigma_split

@[expose] def pqPrfHmacToQ :
    (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → (primSpec + prfHmacSpec).Domain
  | .inl t, x => .inl (t.enc x)
  | .inr m, x => .inr (hmacPrfOracle.enc m x)

@[expose] def pqPrfHmacAnsBack :
    (g : pqPrfHmacIface.Tag) → (x : (pqPrfHmacIface.dom g).denote) →
      (primSpec + prfHmacSpec).Range (pqPrfHmacToQ g x) → (pqPrfHmacIface.cod g).denote
  | .inl t, x, a => t.dec x a
  | .inr m, x, a => hmacPrfOracle.dec m x a

@[expose] def pqPrfHmacAnsFwd :
    (g : pqPrfHmacIface.Tag) → (x : (pqPrfHmacIface.dom g).denote) →
      (pqPrfHmacIface.cod g).denote → (primSpec + prfHmacSpec).Range (pqPrfHmacToQ g x)
  | .inl t, x, y => authPTagAnsFwd t x y
  | .inr _, _, y => y

/-- 6. `pqPrfHmacIface` over `primSpec + prfHmacSpec` (`Auth` `PrfHmac`). -/
@[expose] def pqPrfHmacAnsBridge : PqIfaceAnsBridge pqPrfHmacIface (primSpec + prfHmacSpec) where
  codLay := pqPrfHmacCodLay; toQ := pqPrfHmacToQ; emb := assocEmb
  ansBack := pqPrfHmacAnsBack; ansFwd := pqPrfHmacAnsFwd; ansEnc := primPrfHmacAnsEnc
  enc_eq := by rintro (t | m) x <;> rfl
  dec_heq := by rintro (t | m) x <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr _ => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr _ => rfl
  layK_le | .inl t => authPTagLay_layK t ▸ authPTagK_le t | .inr _ => by simp [pqPrfHmacCodLay, pbLay, layK, LeafSpec.Frame.size]
  layOK_all | .inl t, v => authPTagLay_layOK t v | .inr _, v => pb_layOK 32 v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr _, _, _ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr _, _, _ => rfl
  layEnc_ansBack | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a | .inr _, _, a => pbLay_layEnc 32 a
  sigma_split := primPrfHmac_sigma_split

end Computational.Proofs.WordRAM.Native.PqAnsBridge
