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

/-! # Native answer-layout bit bridges and `ndes_desFOKN'` assembly for PQXDH -/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits packBits)
open ReductionDsl (Sig Ty Ops Comp Iface SigCodec pqAtomicSig PTag drKeyOfV)
open SignalPqxdh (Bytes MessageKeys primSpec sigAndDdhSpec prfMsgKeysSpec prfHmacSpec)
open SignalPqxdh.NativeCodecs (instBitCodecMessageKeys instBitCodecPrimQuery
  instBitCodecPrimAnswer instBitCodecPrimSigma instBitCodecSigQuery instBitCodecSigSigma
  instBitCodecDdhSigma instBitCodecPrfMsgKeysQuery instBitCodecPrfMsgKeysSigma
  instBitCodecPrfHmacQuery instBitCodecPrfHmacSigma)
open SignalPqxdh.Costed (msgKeysT msgKeysV msgKeysOfV FirstMsgPTag AuthPTag pqAuthPrimIface
  sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface)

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

theorem sEnc_eq_aEnc : (sEnc (S := pqAtomicSig)) = aEnc 0 Empty := rfl

theorem pbLay_layEnc (w : ℕ+) (x : List UInt8) :
    layEnc (aEnc 0 Empty) (pbLay (ℓ := 0) (Pt := Empty) w) x = (inferInstance : BitCodec Bytes).encode x := by
  simp only [pbLay, layEnc, pb_aEnc]

theorem bool_layOK {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (v : Bool) :
    LayOK enc (Lay.bool (S := S)) v := by simp only [LayOK]

theorem bool_layEnc {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (a : Bool) :
    layEnc enc (Lay.bool (S := S)) a = (inferInstance : BitCodec Bool).encode a := by simp only [layEnc]; rfl

@[expose] def layNoNat {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .base _ _ => true
  | _, .opt L => layNoNat L
  | _, .prod L M | _, .sum L M => layNoNat L && layNoNat M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

theorem valFitsW_of_layNoNat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote), Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .opt _, _, none, _ => trivial
  | _, .base _ _, _, _, hf => by simpa only [layEnc, ValFitsW] using hf
  | _, .opt L, h, some a, hf => valFitsW_of_layNoNat L h a (fits_mono hf (by simp [layEnc]))
  | _, .prod L M, h, v, hf =>
      ⟨valFitsW_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 v.1 (fits_mono hf (by simp [layEnc])),
       valFitsW_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 v.2 (fits_mono hf (by simp [layEnc]))⟩
  | _, .sum L _, h, .inl a, hf => valFitsW_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 a (fits_mono hf (by simp [layEnc]))
  | _, .sum _ M, h, .inr b, hf => valFitsW_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 b (fits_mono hf (by simp [layEnc]))
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ => Bool.noConfusion h

private theorem layNoNat_props {S : Sig} : ∀ {t : Ty S} (L : Lay t), layNoNat L = true →
    NoListLay L = true ∧ laySlope L ≤ 65 ∧ layConst L ≤ layK L
  | _, .unit, _ | _, .bool, _ | _, .base _ _, _ => ⟨rfl, by simp [laySlope], le_rfl⟩
  | _, .opt L, h => let ⟨a, b, c⟩ := layNoNat_props L h; ⟨a, b, Nat.add_le_add_right c 35⟩
  | _, .prod L M, h | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have ⟨a1, b1, c1⟩ := layNoNat_props L h1; have ⟨a2, b2, c2⟩ := layNoNat_props M h2
      exact ⟨by simp [NoListLay, a1, a2], Nat.max_le.2 ⟨b1, b2⟩, by simp only [layConst, layK]; omega⟩
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

theorem noListLay_of_layNoNat {S : Sig} {t : Ty S} (L : Lay t) (h : layNoNat L = true) : NoListLay L = true :=
  (layNoNat_props L h).1

private theorem layEnc_length_le_wordEnc_mul {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote), (layEnc sEnc L v).length ≤ (t.wordEnc w v).length * w
  | _, .unit, _, _ => by simp [layEnc, ReductionDsl.Ty.wordEnc]
  | _, .bool, _, _ | _, .opt _, _, none => by simp [layEnc, ReductionDsl.Ty.wordEnc]; omega
  | _, .base b _, _, v => by
      have := le_wordsFor_mul hw ((SigCodec.codec b).encode v).length
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw, Nat.add_mul, Nat.one_mul, layEnc, sEnc]; omega
  | _, .opt L, h, some a => by
      have := layEnc_length_le_wordEnc_mul hw L h a
      simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .prod L M, h, v => by
      have := layEnc_length_le_wordEnc_mul hw L (Bool.and_eq_true_iff.1 h).1 v.1
      have := layEnc_length_le_wordEnc_mul hw M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_append, Nat.add_mul]; omega
  | _, .sum L _, h, .inl a => by
      have := layEnc_length_le_wordEnc_mul hw L (Bool.and_eq_true_iff.1 h).1 a
      simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .sum _ M, h, .inr b => by
      have := layEnc_length_le_wordEnc_mul hw M (Bool.and_eq_true_iff.1 h).2 b
      simp only [layEnc, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ => Bool.noConfusion h

theorem layEnc_length_le_wordCodec {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hno : layNoNat L = true) (v : t.denote) :
    (layEnc sEnc L v).length ≤ (@BitCodec.encode _ (t.wordCodec w) v).length := by
  rw [encode_length w t v, Nat.max_eq_left hw]; exact layEnc_length_le_wordEnc_mul hw L hno v

@[expose] def msgKeysLay : Lay (S := pqAtomicSig) msgKeysT := .prod (pbLay 32) (.prod (pbLay 32) (pbLay 16))

theorem msgKeysLay_layOK (v : msgKeysT.denote) : LayOK (aEnc 0 Empty) msgKeysLay v := by
  simp only [msgKeysLay, LayOK]; exact ⟨pb_layOK 32 v.1, pb_layOK 32 v.2.1, pb_layOK 16 v.2.2⟩

theorem msgKeysLay_layEnc (k : MessageKeys) :
    layEnc (aEnc 0 Empty) msgKeysLay (msgKeysV k) = instBitCodecMessageKeys.encode k := by
  simp only [msgKeysLay, layEnc, msgKeysV, pbLay_layEnc]; exact (List.append_assoc _ _ _).symm

@[expose] def fmTagLay : (t : FirstMsgPTag) → Lay t.cod
  | .rootCreateChain => .prod (pbLay 32) (pbLay 32)
  | .chainKdfSeed | .chainKdfNext => pbLay 32
  | .spqrInitSend p c => .opt (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))
  | .spqrInitRecv p _ => .opt (.prod (pbLay p) (.opt (pbLay 32)))
  | .deriveMsgKeys _ => msgKeysLay
  | .aeadEnc _ _ c => pbLay c
  | .aeadDec _ _ m => .opt (pbLay m)

private theorem fmTagLay_layOK (t : FirstMsgPTag) (v : t.cod.denote) : LayOK (aEnc 0 Empty) (fmTagLay t) v := by
  cases t with
  | rootCreateChain => simp only [fmTagLay, LayOK]; exact ⟨pb_layOK 32 v.1, pb_layOK 32 v.2⟩
  | chainKdfSeed | chainKdfNext => exact pb_layOK 32 v
  | aeadEnc _ _ c => exact pb_layOK c v
  | spqrInitSend p c => exact layOK_opt_all _ _ (fun a => by simp only [LayOK]; exact ⟨pb_layOK p a.1, layOK_opt_all _ (pbLay 32) (pb_layOK 32) a.2.1, pb_layOK c a.2.2⟩) v
  | spqrInitRecv p _ => exact layOK_opt_all _ _ (fun a => by simp only [LayOK]; exact ⟨pb_layOK p a.1, layOK_opt_all _ (pbLay 32) (pb_layOK 32) a.2⟩) v
  | deriveMsgKeys _ => exact msgKeysLay_layOK v
  | aeadDec _ _ m => exact layOK_opt_all _ (pbLay m) (pb_layOK m) v

@[expose] def authPTagLay : (t : AuthPTag) → Lay t.cod
  | .inl t => ptagLay (ℓ := 0) (Pt := Empty) t
  | .inr t => fmTagLay t

@[expose] def authPTagK : AuthPTag → Nat
  | .inl t => ptagK t
  | .inr .rootCreateChain => 306
  | .inr .chainKdfSeed | .inr .chainKdfNext | .inr (.aeadEnc _ _ _) => 147
  | .inr (.spqrInitSend _ _) => 535
  | .inr (.spqrInitRecv _ _) => 376
  | .inr (.deriveMsgKeys _) => 465
  | .inr (.aeadDec _ _ _) => 182

theorem authPTagLay_layK : ∀ t, layK (authPTagLay t) = authPTagK t
  | .inl t => ptagLay_layK t | .inr t => by cases t <;> rfl

theorem authPTagK_le : ∀ t, authPTagK t ≤ 535
  | .inl t => by cases t <;> simp [authPTagK, ptagK] | .inr t => by cases t <;> simp [authPTagK]

theorem authPTagLay_layWB : ∀ t, layWB (authPTagLay t) = 0
  | .inl t => ptagLay_layWB t | .inr t => by cases t <;> rfl

theorem authPTagLay_noNat : ∀ t, layNoNat (authPTagLay t) = true
  | .inl t => by cases t <;> rfl | .inr t => by cases t <;> rfl

theorem authPTagLay_layOK : ∀ t v, LayOK (aEnc 0 Empty) (authPTagLay t) v
  | .inl t, v => ptagLay_layOK t v | .inr t, v => fmTagLay_layOK t v

@[expose] def ptagAnsFwd : (t : PTag) → (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) →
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

private theorem ptagLay_layEnc_primAnswer (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote)
    (a : primSpec (t.enc (ℓ := 0) (Pt := Empty) x)) :
    layEnc (aEnc 0 Empty) (ptagLay t) (t.dec (ℓ := 0) (Pt := Empty) x a) =
      (instBitCodecPrimAnswer (t.enc (ℓ := 0) (Pt := Empty) x)).encode a := by
  cases t with
  | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; apply ptagLay_layEnc
  | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; apply ptagLay_layEnc
  | hkdfDerive96 w => cases a with | mk rk ck pk => exact ptagLay_layEnc_hkdf w rk ck pk
  | _ => apply ptagLay_layEnc

@[expose] def fmTagAnsFwd : (t : FirstMsgPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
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

theorem fmTagLay_layEnc_primAnswer (t : FirstMsgPTag) (x : t.dom.denote) (a : primSpec (t.enc x)) :
    layEnc (aEnc 0 Empty) (fmTagLay t) (t.dec x a) = (instBitCodecPrimAnswer (t.enc x)).encode a := by
  cases t with
  | rootCreateChain => rcases x with ⟨_, _⟩; rcases a with ⟨_, _⟩; simp only [fmTagLay, FirstMsgPTag.dec, FirstMsgPTag.enc, layEnc, pbLay_layEnc]; rfl
  | chainKdfSeed | chainKdfNext => exact pbLay_layEnc 32 a
  | spqrInitSend p c =>
      rcases x with ⟨_, _⟩
      exact layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p) (.prod (.opt (pbLay 32)) (pbLay c)))
        (inferInstance : BitCodec (Bytes × Option Bytes × Bytes))
        (fun ⟨_, u2, _⟩ => by simp only [layEnc, pbLay_layEnc, layEnc_opt_codec (aEnc 0 Empty) (pbLay 32) (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2]; rfl) a
  | spqrInitRecv p _ =>
      rcases x with ⟨_, _⟩
      exact layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p) (.opt (pbLay 32)))
        (inferInstance : BitCodec (Bytes × Option Bytes))
        (fun ⟨_, u2⟩ => by simp only [layEnc, pbLay_layEnc, layEnc_opt_codec (aEnc 0 Empty) (pbLay 32) (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2]; rfl) a
  | deriveMsgKeys _ => rcases x with ⟨_, _⟩; exact msgKeysLay_layEnc a
  | aeadEnc _ _ c => rcases x with ⟨_, _, _⟩; exact pbLay_layEnc c a
  | aeadDec _ _ m => rcases x with ⟨_, _, _⟩; exact layEnc_opt_codec _ (pbLay m) (inferInstance : BitCodec Bytes) (pbLay_layEnc m) a

@[expose] def authPTagAnsFwd : (t : AuthPTag) → (x : t.dom.denote) → t.cod.denote → primSpec (t.enc x)
  | .inl t => ptagAnsFwd t | .inr t => fmTagAnsFwd t

theorem authPTag_dec_ansFwd : ∀ (t : AuthPTag) x y, t.dec x (authPTagAnsFwd t x y) = y
  | .inl t, _, y => by cases t with | hkdfDerive96 _ => rcases y with ⟨_, _, _⟩; rfl | _ => rfl
  | .inr t, x, y => fmTag_dec_ansFwd t x y

theorem authPTag_ansFwd_dec : ∀ (t : AuthPTag) x a, authPTagAnsFwd t x (t.dec x a) = a
  | .inl t, _, a => by cases t with | hkdfDerive96 _ => cases a; rfl | _ => rfl
  | .inr t, _, a => by cases t with | deriveMsgKeys _ => cases a; rfl | _ => rfl

theorem authPTagLay_layEnc_primAnswer : ∀ (t : AuthPTag) x a,
    layEnc (aEnc 0 Empty) (authPTagLay t) (t.dec x a) = (instBitCodecPrimAnswer (t.enc x)).encode a
  | .inl t, x, a => ptagLay_layEnc_primAnswer t x a
  | .inr t, x, a => fmTagLay_layEnc_primAnswer t x a

@[expose] def pqAuthPrimCodLay (t : pqAuthPrimIface.Tag) : Lay (pqAuthPrimIface.cod t) := authPTagLay t

@[expose] def pqAuthSigDdhCodLay : (g : pqAuthSigAndDdhIface.Tag) → Lay (pqAuthSigAndDdhIface.cod g)
  | .inl t => authPTagLay t | .inr (.inl _) => pbLay 64 | .inr (.inr ()) => .bool

@[expose] def pqPrfMkCodLay : (g : pqPrfMkIface.Tag) → Lay (pqPrfMkIface.cod g)
  | .inl t => authPTagLay t | .inr _ => msgKeysLay

@[expose] def pqPrfHmacCodLay : (g : pqPrfHmacIface.Tag) → Lay (pqPrfHmacIface.cod g)
  | .inl t => authPTagLay t | .inr _ => pbLay 32

@[expose] def primAnsEnc (q : primSpec.Domain) (a : primSpec.Range q) : List Bool := (instBitCodecPrimAnswer q).encode a
theorem nwRegs_regC_regQ : NwRegs regC regQ := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem regX_ne_regHp : regX ≠ regHp := by decide
theorem keep_regFp (i : Fin numRegs) (hi : i = regFp) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  subst hi; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

@[expose] def assocEmb {ι₁ ι₂ : Type} : ι₁ ⊕ ι₂ → (ℕ ⊕ ι₁) ⊕ ι₂
  | .inl q => .inl (.inr q) | .inr q => .inr q

structure PqIfaceAnsBridge {ιT ιW : Type} {T : OracleSpec ιT} (I : Iface pqAtomicSig T) (W : OracleSpec ιW)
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
  sigma_split : ∀ q a, BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') = BitCodec.encode q ++ ansEnc q a

namespace PqIfaceAnsBridge
variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (B : PqIfaceAnsBridge I W)

theorem layW (w : Nat) (g : I.Tag) : LayW w (B.codLay g) := layW_of_le (B.codLay g) (by rw [B.layWB_zero g]; exact Nat.zero_le w)

theorem pair_encode_split (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q' : W.Domain, W.Range q') =
      BitCodec.encode (B.toQ g x) ++ layEnc sEnc (B.codLay g) y := by
  rw [B.sigma_split, ← B.back_fwd g x y, B.layEnc_ansBack, B.fwd_back]

theorem ndesSlopeTD_le (w : Nat) (g : I.Tag) (n : Nat) : ndesSlopeTD (B.codLay g) w n ≤ 67 * n + w + 555 := by
  unfold ndesSlopeTD; have ⟨_, hs, hc0⟩ := layNoNat_props (B.codLay g) (B.noNat g)
  have hc := le_trans hc0 (B.layK_le g); have := Nat.mul_le_mul_right n (show laySlope (B.codLay g) + 2 ≤ 67 by omega); omega

theorem layEnc_length_le_of_wordCodec_le {w : Nat} (hw : 0 < w) {k : Nat} (g : I.Tag) (y : (I.cod g).denote)
    (hy : (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ k) : (layEnc sEnc (B.codLay g) y).length ≤ k :=
  le_trans (layEnc_length_le_wordCodec hw (B.codLay g) (B.noNat g) y) hy

@[expose] def desCode (w : Nat) (hw : 0 < w) (g : I.Tag) (o : Nat) : List (RAMInstr numRegs) :=
  nwCode (ndes w sEnc hw (B.codLay g) (B.layW w g)) regC regQ regX o

@[expose] def desLen (w : Nat) (hw : 0 < w) (g : I.Tag) : Nat := 8 + (ndes w sEnc hw (B.codLay g) (B.layW w g)).len + 1

theorem desCode_length (w : Nat) (hw : 0 < w) (g : I.Tag) (o : Nat) : (B.desCode w hw g o).length = B.desLen w hw g :=
  Computational.Proofs.WordRAM.Native.DesFOKN.nwCode_length _ _ _ _ _

theorem desFOKN_of_fits {w : Nat} (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (hc : BlockAt p o (B.desCode w hw g o)) :
    DesFOKN (spec := spec) w M sEnc p o (B.desLen w hw g) hb regC regQ regT regX (· = regFp)
      (I.cod g) (ndesSlopeTD (B.codLay g) w) (fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length) :=
  ndes_desFOKN_slope (B.codLay g) (B.layW w g) (noListLay_of_layNoNat _ (B.noNat g)) hw M p o hb
    regC regQ regT regX (· = regFp) _ nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ => ⟨hbs, B.layOK_all g v, valFitsW_of_layNoNat _ (B.noNat g) v (hbs ▸ hf)⟩) hc

@[expose] def nativeAnsA (cap : Nat) : AnsPred I := fun g _ y => (layEnc sEnc (B.codLay g) y).length ≤ cap

theorem nativeAnsA_of_wordCodec_le {w cap : Nat} (hw : 0 < w) {Bg : I.Tag → Nat} (hBg : ∀ g, Bg g ≤ cap)
    {g : I.Tag} {x : (I.dom g).denote} {y : (I.cod g).denote}
    (hy : (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ Bg g) : B.nativeAnsA cap g x y :=
  le_trans (B.layEnc_length_le_of_wordCodec_le hw g y hy) (hBg g)

theorem lenGuard_aGuardOK {w cap : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hsplit : ∀ g x y, BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ layEnc sEnc (B.codLay g) y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : Nat} (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    AGuardOK w M (B.nativeAnsA cap) p o 5 regQ regC regT (fun _ => 4) :=
  lenGuardOK (fun g _ y => (layEnc sEnc (B.codLay g) y).length) (fun _ _ _ => Iff.rfl)
    (fun g x y => by rw [hsplit g x y, List.length_append]) hcap hblk (by decide)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

theorem queryPrimOKN_of_ser {O : Ops pqAtomicSig} {w cap : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (hcap : Fits w cap) (g : I.Tag)
    (hsplit : ∀ g' x y, BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g', x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ layEnc sEnc (B.codLay g') y)
    {serC : Nat → List (RAMInstr numRegs)} {lS : Nat} (hlS : ∀ o, (serC o).length = lS)
    {tS : (I.dom g).denote → Nat} {KeepS : Fin numRegs → Prop} (hKS : KeepS regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M sEnc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x → ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, [])) :
    PrimOKC (O := O) w M sEnc (B.nativeAnsA cap) (codeQueryN serC (pqLenGuardBlk cap) (B.desCode w hw g) lS 5)
      (lS + 5 + B.desLen w hw g + 12) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + cap
        2 * tS x + Lx + 4 + ndesSlopeTD (B.codLay g) w cap + 12) :=
  queryPrimOKN_suf (O := O) (Lsuf := fun _ => cap) (KeepD := (· = regFp))
    (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
    hw g hlS (pqLenGuardBlk_length cap) (B.desCode_length w hw g) hKS rfl hS hOut hdec
    (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk) (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
    (fun x y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hcap hy⟩, hy, hsplit g x y⟩)
    (fun x y hy => by rw [hsplit g x y, List.length_append]; exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)
end PqIfaceAnsBridge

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
  layK_le t := authPTagLay_layK t ▸ authPTagK_le t
  layOK_all := authPTagLay_layOK
  back_fwd := authPTag_dec_ansFwd
  fwd_back := authPTag_ansFwd_dec
  layEnc_ansBack := authPTagLay_layEnc_primAnswer
  sigma_split _ _ := rfl

@[expose] def pqAuthSigDdhToQ : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → (primSpec + sigAndDdhSpec).Domain
  | .inl t, x => .inl (t.enc x) | .inr c, x => .inr (sigAndDdhOracle.enc c x)

@[expose] def pqPrfMkToQ : (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → (primSpec + prfMsgKeysSpec).Domain
  | .inl t, x => .inl (t.enc x) | .inr s, x => .inr (msgKeyPrfOracle.enc s x)

@[expose] def pqPrfHmacToQ : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → (primSpec + prfHmacSpec).Domain
  | .inl t, x => .inl (t.enc x) | .inr m, x => .inr (hmacPrfOracle.enc m x)

@[expose] def pqAuthSigDdhAnsBridge : PqIfaceAnsBridge pqAuthSigAndDdhIface (primSpec + sigAndDdhSpec) where
  codLay := pqAuthSigDdhCodLay
  toQ := pqAuthSigDdhToQ
  emb := assocEmb
  ansBack | .inl t, x, a => t.dec x a | .inr c, x, a => sigAndDdhOracle.dec c x a
  ansFwd | .inl t, x, y => authPTagAnsFwd t x y | .inr (.inl _), _, y | .inr (.inr ()), _, y => y
  ansEnc | .inl q, a => primAnsEnc q a | .inr (.inl _), a => (inferInstance : BitCodec Bytes).encode a | .inr (.inr _), a => (inferInstance : BitCodec Bool).encode a
  enc_eq := by rintro (_ | _) _ <;> rfl
  dec_heq := by rintro (_ | _) _ <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr (.inl _) | .inr (.inr ()) => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr (.inl _) | .inr (.inr ()) => rfl
  layK_le | .inl t => authPTagLay_layK t ▸ authPTagK_le t | .inr (.inl _) => by simp [pqAuthSigDdhCodLay, pbLay, layK, LeafSpec.Frame.size] | .inr (.inr ()) => by decide
  layOK_all | .inl t, v => authPTagLay_layOK t v | .inr (.inl _), v => pb_layOK 64 v | .inr (.inr ()), v => bool_layOK v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl
  layEnc_ansBack | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a | .inr (.inl _), _, a => pbLay_layEnc 64 a | .inr (.inr ()), _, a => bool_layEnc a
  sigma_split q a := by rcases q with _ | (_ | _) <;> rfl

@[expose] def pqPrfMkAnsBridge : PqIfaceAnsBridge pqPrfMkIface (primSpec + prfMsgKeysSpec) where
  codLay := pqPrfMkCodLay
  toQ := pqPrfMkToQ
  emb := assocEmb
  ansBack | .inl t, x, a => t.dec x a | .inr s, x, a => msgKeyPrfOracle.dec s x a
  ansFwd | .inl t, x, y => authPTagAnsFwd t x y | .inr _, _, y => msgKeysOfV y
  ansEnc | .inl q, a => primAnsEnc q a | .inr _, a => instBitCodecMessageKeys.encode a
  enc_eq := by rintro (_ | _) _ <;> rfl
  dec_heq := by rintro (_ | _) _ <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr _ => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr _ => rfl
  layK_le | .inl t => authPTagLay_layK t ▸ authPTagK_le t | .inr _ => by simp [pqPrfMkCodLay, msgKeysLay, pbLay, layK, LeafSpec.Frame.size]
  layOK_all | .inl t, v => authPTagLay_layOK t v | .inr _, v => msgKeysLay_layOK v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr _, _, ⟨_, _, _⟩ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr _, _, ⟨_, _, _⟩ => rfl
  layEnc_ansBack | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a | .inr _, _, a => msgKeysLay_layEnc a
  sigma_split q a := by rcases q with _ | _ <;> rfl

@[expose] def pqPrfHmacAnsBridge : PqIfaceAnsBridge pqPrfHmacIface (primSpec + prfHmacSpec) where
  codLay := pqPrfHmacCodLay
  toQ := pqPrfHmacToQ
  emb := assocEmb
  ansBack | .inl t, x, a => t.dec x a | .inr m, x, a => hmacPrfOracle.dec m x a
  ansFwd | .inl t, x, y => authPTagAnsFwd t x y | .inr _, _, y => y
  ansEnc | .inl q, a => primAnsEnc q a | .inr _, a => (inferInstance : BitCodec Bytes).encode a
  enc_eq := by rintro (_ | _) _ <;> rfl
  dec_heq := by rintro (_ | _) _ <;> rfl
  layWB_zero | .inl t => authPTagLay_layWB t | .inr _ => rfl
  noNat | .inl t => authPTagLay_noNat t | .inr _ => rfl
  layK_le | .inl t => authPTagLay_layK t ▸ authPTagK_le t | .inr _ => by simp [pqPrfHmacCodLay, pbLay, layK, LeafSpec.Frame.size]
  layOK_all | .inl t, v => authPTagLay_layOK t v | .inr _, v => pb_layOK 32 v
  back_fwd | .inl t, x, y => authPTag_dec_ansFwd t x y | .inr _, _, _ => rfl
  fwd_back | .inl t, x, a => authPTag_ansFwd_dec t x a | .inr _, _, _ => rfl
  layEnc_ansBack | .inl t, x, a => authPTagLay_layEnc_primAnswer t x a | .inr _, _, a => pbLay_layEnc 32 a
  sigma_split q a := by rcases q with _ | _ <;> rfl

end Computational.Proofs.WordRAM.Native.PqAnsBridge
