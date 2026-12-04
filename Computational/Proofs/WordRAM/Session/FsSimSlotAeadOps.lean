/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import slotPadI, slotSiteD, slotLiftE, SlotAdBound, and WireSaltCtBound appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotOps  -- proof-setup: allow-public-import lifted expression combinators and pure-op bounds appear in public theorem signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import lHeaderExpr, aeadKEncExpr, aeadREncExpr, aeadKDecExpr, aeadRDecExpr appear in public signatures
import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.LinkSlices
import Mathlib.Data.Nat.Log

/-!
# Lifted `SlotG` Header & AEAD Expression Macros (`FsSimSlotAeadOps`)

**Not trusted.** Reusable `SessOK` (`compFitsW` + guarded-support postcondition + `dynX ≤ B`)
lemmas for the 5 lifted symmetric/AEAD expression macros used by both `slotSaltRed`
(**SESS-FS-2**) and `slotWireRed` (**SESS-FS-4**):

- `slotLiftE_lHeaderExpr_ok` (`≤ Ba + 2 ^ 21`)
- `slotLiftE_aeadKEncExpr_ok` (`≤ 20000 * ℓ + 2 ^ 27`, post `WireSaltCtBound (24 * ℓ + 2 ^ 16) ct`)
- `slotLiftE_aeadREncExpr_ok` (`≤ 20000 * ℓ + 2 ^ 28`, post `WireSaltCtBound (24 * ℓ + 2 ^ 16) ct`)
- `slotLiftE_aeadKDecExpr_ok` (`≤ 340 * cap + 2000 * ℓ + 2 ^ 26`)
- `slotLiftE_aeadRDecExpr_ok` (`≤ 340 * cap + 2000 * ℓ + 2 ^ 27`)
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SlotG sessionRAMTimeMax)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp Env Expr IdKey PK
  PlainT Ty U32 U64 U8 Var atomicFsOps atomicPureOps atomicSig bits derivedMsgKeysT signalParsedT
  slotAdT wireSaltCtT wireSignalHdrT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  pkLitExpr saltOfSlotAdExpr toLEBytes8_length)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound WireSaltCtBound
  fits_bytes_of_len fits_of_lt_2p64 fits_opFitsK_of_headroom fsCovPrimAns_aes256CbcEnc_len
  fsCovPrimAns_signalMsgEncode_len inlR_renameM sessOK_ite_max slotE slotEC
  slotEC_sym_XQ_aes256CbcDec slotEC_sym_XQ_aes256CbcEnc slotEC_sym_XQ_deriveMsgKeys
  slotEC_sym_XQ_signalMsgEncode slotEC_sym_XQ_signalMsgVerifyMac slotE_opX_le slotLiftE slotPadI
  slotSiteD valFitsW_bv128 valFitsW_bv256 valFitsW_idKey valFitsW_pk valFitsW_plain valFitsW_u32
  valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (bv256Eq_op_ok eqWireSignalHdrExpr_ok
  idKeyLitExpr_ok pkLitExpr_ok qFree_eqWireSignalHdrExpr qFree_idKeyLitExpr qFree_pkLitExpr
  sessOK_wk1 sessOK_wkTop1 slotLiftE_and slotLiftE_caseOpt slotLiftE_letE_eq slotLiftE_opPtEncPk
  slotLiftE_pair slotLiftE_renameM slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps

section PureOpBounds

variable {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}

private theorem cbc_len_le_headroom (k : ℕ) (hk : k ≤ 24 * ℓ + 2 ^ 16) :
    k ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  unfold sessQueryMaxSlot; omega

end PureOpBounds

/-! ## 2. Lifted `opSym` Query Primitives (`slotLiftE`) -/

section OpSymComb

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)

private theorem slotLiftE_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (c d : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite b c d) = false) :
    slotLiftE hw0 C encT (.ite b c d) =
      .bind (slotLiftE hw0 C encT b)
        (.ite (.var .zero) (slotLiftE hw0 C encT c).wk1 (slotLiftE hw0 C encT d).wk1) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite b c d) = true
    then _ else _) = _
  rw [hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

private theorem slotLiftE_sym_query {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : AtomicSymOp)
    (hIs : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (.inr (.inr s))).isSome = true)
    {P : Env Γ → Prop} {Q : Env Γ → (AtomicSymOp.cod ℓ Pt s).denote → Prop}
    {Qa : Env Γ → (AtomicSymOp.dom ℓ Pt s).denote → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.dom ℓ Pt s)} {Ba Bq : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT a) Qa Ba)
    (hQ : ∀ ρ x, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      (slotEC ℓ Pt C encT w hw0 n).queryX (.inl (.inl ⟨.inr (.inr s), hIs⟩)) x ≤ Bq)
    (hAns : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl ⟨.inr (.inr s), hIs⟩)) x y →
      ValFitsW w (aEnc ℓ Pt) (AtomicSymOp.cod ℓ Pt s) y ∧ Q ρ y) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (opSym ℓ Pt C encT s a)) Q (Ba + Bq) := by
  let g : (slotPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨.inr (.inr s), hIs⟩)
  change SessOK _ _ _ _ _ (.bind (slotLiftE hw0 C encT a)
    (.bind (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero)) (.ret (.var .zero)))) _ _
  have hq : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env ((slotPadI ℓ Pt C encT w hw0).dom g :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero))
      (fun ρ' y => Q (envTl ρ') y) (0 + Bq) :=
    ⟨fun ρ' hp hρ' => ⟨trivial, fun y hy => by
        cases ρ' with
        | cons x ρ0 => exact (hAns ρ0 x y hp.1 hρ'.2 hp.2 hy).1⟩,
     fun ρ' hp hρ' y hy => by
        cases ρ' with
        | cons x ρ0 =>
          exact (hAns ρ0 x y hp.1 hρ'.2 hp.2
            (gsupp_query_inr_subset (fsSlotPadA ℓ Pt C encT w hw0 n) g x hy)).2,
     fun ρ' hp hρ' => by
        cases ρ' with
        | cons x ρ0 =>
          dsimp only [dynX, exprWork, slotSiteD]
          exact Nat.add_le_add (le_refl 0) (hQ ρ0 x hp.1 hρ'.2 hp.2)⟩
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env ((slotPadI ℓ Pt C encT w hw0).cod g ::
          (slotPadI ℓ Pt C encT w hw0).dom g :: Γ) =>
        (P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
          Q (envTl (envTl ρ'')) (envHd ρ''))
      (.ret (.var .zero)) (fun ρ'' y => Q (envTl (envTl ρ'')) y) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial)
      (fun ρ'' hp _ => by cases ρ'' with | cons _ _ => exact hp.2) (fun _ _ _ => le_refl 0)
  have hinner : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env ((slotPadI ℓ Pt C encT w hw0).dom g :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.bind (.query (I := slotPadI ℓ Pt C encT w hw0) g (.var .zero)) (.ret (.var .zero)))
      (fun ρ' y => Q (envTl ρ') y) (0 + Bq + 0) :=
    SessOK.bind (Qb := fun ρ' y => Q (envTl ρ') y) hq hret
  have hAll := SessOK.bind (Qb := Q) ha hinner
  exact hAll.conseq (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.zero_add, Nat.add_zero]; exact le_rfl)


theorem slotLiftE_signalMsgEncode {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.signalMsgEncode.dom ℓ Pt)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT a)
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128) Ba) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (opSym ℓ Pt C encT .signalMsgEncode a))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (Ba + (4000 * ℓ + 2 ^ 24)) :=
  slotLiftE_sym_query hw0 C encT .signalMsgEncode rfl ha
    (fun _ x _ _ hx => slotEC_sym_XQ_signalMsgEncode (n := n) hw0 C encT rfl x hx.1 hx.2.1 hx.2.2)
    (fun _ _ raw _ _ _ hraw =>
      let hlen := fsCovPrimAns_signalMsgEncode_len (n := n) (C := C) (encT := encT) rfl raw hraw
      ⟨fits_bytes_of_len hWin hℓ hW raw (cbc_len_le_headroom (n := n) _ hlen), hlen⟩)


end OpSymComb

section ConcreteMacros

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtLe : Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt ≤ 512)
  (hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
    Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

private theorem slotE_opX_le_fsSiteOpX {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) :
    (slotE ℓ Pt C encT w).opX o x ≤
      Computational.Proofs.WordRAM.Session.FsSim2Ops.fsSiteOpX ℓ Pt C encT w o x := by
  rw [show slotE ℓ Pt C encT w =
      Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0 ℓ Pt C encT w from
      Computational.Proofs.WordRAM.Session.FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  rcases o with o₁ | _
  · cases hio : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ with
    | none =>
      have h0 : (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
          (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase (atomicPureOps ℓ Pt))
          (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w)).opX o₁ x = 0 :=
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE_opX_none _ _ hio x
      exact h0.le.trans (Nat.zero_le _)
    | some io =>
      exact Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0_opTableOKSize ℓ Pt C encT w hw64
        (.inl o₁)
        (by
          show Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ ≠ none
          rw [hio]; exact Option.some_ne_none io) x
  · exact Nat.zero_le _

omit [BitCodec Pt] [Zero Pt] in
private theorem qFree_lHeaderExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lHeaderExpr ℓ Pt C encT aE) = false := by
  dsimp only [lHeaderExpr, qFree, opPure, opPtEncPk]
  rw [qFree_pkLitExpr]
  cases qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) aE <;> rfl

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_lHeaderExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (haq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) aE = true)
    {P : Env Γ → Prop} {Ba : ℕ}
    (ha : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) aE ρ ∧ exprWork (slotE ℓ Pt C encT w).opX aE ρ ≤ Ba) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (lHeaderExpr ℓ Pt C encT aE))
      (fun ρ h => h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2)
      (Ba + 2 ^ 21) := by
  have hA : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT aE) (fun ρ v => v = aE.eval ρ) Ba :=
    slotLiftE_ret_of_qFree hw0 C encT haq (fun ρ hp hρ => (ha ρ hp hρ).1)
      (fun _ _ _ => rfl) (fun ρ hp hρ => (ha ρ hp hρ).2)
  let srkE : Expr (atomicFsOps ℓ Pt C encT) (slotAdT :: Γ) PK :=
    .caseOpt (.snd (.fst (.snd (.var .zero))))
      (pkLitExpr ℓ Pt C encT dummyKey) (opPtEncPk ℓ Pt C encT (.var .zero))
  have hqSrk : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) srkE = false := by
    dsimp only [srkE, qFree, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hSrk : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT srkE) (fun _ _ => True) (0 + max (2 ^ 19) (0 + (2 ^ 20 + 6))) :=
    slotLiftE_caseOpt hw0 C encT (Qa := fun _ _ => True) (Q := fun _ _ => True) hqSrk
      (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ => le_refl 0))
      (slotLiftE_ret_of_qFree hw0 C encT (qFree_pkLitExpr C encT dummyKey)
        (fun ρ' _ _ => (pkLitExpr_ok hWin hℓ hW C encT dummyKey ρ').1)
        (fun _ _ _ => trivial)
        (fun ρ' _ _ => (pkLitExpr_ok hWin hℓ hW C encT dummyKey ρ').2))
      (slotLiftE_opPtEncPk hw0 C encT hWin hPtLe hPtEq
        (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))
  have hu8 : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit :
        Expr _ (slotAdT :: Γ) U8))
      (fun _ _ => True) (2 ^ 16) :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, valFitsW_u8 hWin.1 _, (Computational.Proofs.WordRAM.Session.FsSim2Ops.u8Lit_op_ok (Pt := Pt) hWin hℓ hW C encT currentVersion).1⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by
        show 0 + (slotE ℓ Pt C encT w).opX (.inl (.u8Lit currentVersion)) () ≤ 2 ^ 16
        exact (Nat.zero_add _).trans_le ((slotE_opX_le_fsSiteOpX hWin.1 C encT (.inl (.u8Lit currentVersion)) ()).trans
          (Computational.Proofs.WordRAM.Session.FsSim2Ops.u8Lit_op_ok (Pt := Pt) hWin hℓ hW C encT currentVersion).2))
  have hu32 : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT (.pair
        (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var .zero)) (.nat 1)))
        (.fst (.snd (.snd (.var .zero)))) : Expr _ (slotAdT :: Γ) (.prod U32 U32)))
      (fun _ _ => True) (2 ^ 16) :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun ρ' _ hρ' => by
        cases ρ' with
        | cons a _ =>
          have hSub : Fits w (a.1 - 1) := lt_of_le_of_lt (Nat.sub_le _ _) hρ'.1.1
          exact ⟨⟨⟨trivial, fits_of_lt_2p64 hWin.1 (by decide)⟩, valFitsW_u32 hWin.1 _,
            (Computational.Proofs.WordRAM.Session.FsSim2Ops.u32OfNat_op_ok (Pt := Pt) hWin hℓ hW C encT _ hSub).1⟩, trivial⟩)
      (fun _ _ _ => trivial)
      (fun ρ' _ hρ' => by
        cases ρ' with
        | cons a _ =>
          have hSub : Fits w (a.1 - 1) := lt_of_le_of_lt (Nat.sub_le _ _) hρ'.1.1
          change ((0 + 0) + (slotE ℓ Pt C encT w).opX (.inl .u32OfNat) (a.1 - 1)) + 0 ≤ 2 ^ 16
          have h := (slotE_opX_le_fsSiteOpX hWin.1 C encT (.inl .u32OfNat) (a.1 - 1)).trans
            (Computational.Proofs.WordRAM.Session.FsSim2Ops.u32OfNat_op_ok (Pt := Pt) hWin hℓ hW C encT (a.1 - 1) hSub).2
          omega)
  have hTail : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT (.pair (.fst (.snd (.snd (.snd (.var .zero)))))
        (.snd (.snd (.snd (.snd (.snd (.var .zero)))))) :
        Expr _ (slotAdT :: Γ) (.prod (B 32) (.opt (B 32)))))
      (fun ρ' p => p.1 = (aE.eval (envTl ρ')).2.2.2.1 ∧ p.2 = (aE.eval (envTl ρ')).2.2.2.2.2) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ' hp _ => by cases ρ' with | cons a _ => exact ⟨congrArg (fun x => x.2.2.2.1) hp.2,
        congrArg (fun x => x.2.2.2.2.2) hp.2⟩)
      (fun _ _ _ => le_refl 0)
  have hqS1 : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.pair srkE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var .zero)) (.nat 1)))
        (.fst (.snd (.snd (.var .zero)))))) = false := by
    dsimp only [qFree, opPure, srkE, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqS2 : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.pair (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit)
        (.pair srkE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var .zero)) (.nat 1)))
          (.fst (.snd (.snd (.var .zero))))))) = false := by
    dsimp only [qFree, opPure, srkE, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqTop : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.pair
        (.pair (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit)
          (.pair srkE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var .zero)) (.nat 1)))
            (.fst (.snd (.snd (.var .zero)))))))
        (.pair (.fst (.snd (.snd (.snd (.var .zero)))))
          (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))) = false := by
    dsimp only [qFree, opPure, srkE, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hBody : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT :: Γ) => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ'))
      (slotLiftE hw0 C encT (.pair
        (.pair (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit)
          (.pair srkE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var .zero)) (.nat 1)))
            (.fst (.snd (.snd (.var .zero)))))))
        (.pair (.fst (.snd (.snd (.snd (.var .zero)))))
          (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))))
      (fun ρ' h => h.2.1 = (aE.eval (envTl ρ')).2.2.2.1 ∧ h.2.2 = (aE.eval (envTl ρ')).2.2.2.2.2)
      ((2 ^ 16 + ((0 + max (2 ^ 19) (0 + (2 ^ 20 + 6))) + 2 ^ 16)) + 0) :=
    (slotLiftE_pair hw0 C encT hqTop
      (slotLiftE_pair hw0 C encT hqS2 hu8 (slotLiftE_pair hw0 C encT hqS1 hSrk hu32))
      hTail).conseq (fun _ h => h) (fun _ _ _ h => h.2) le_rfl
  dsimp only [lHeaderExpr]
  rw [slotLiftE_letE_eq hw0 C encT _ _ (qFree_lHeaderExpr C encT aE)]
  have hAll := SessOK.bind
    (Qb := fun ρ (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
      h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2) hA hBody
  exact hAll.conseq (fun _ h => h) (fun _ _ _ h => h)
    (Nat.add_le_add_left (by decide) Ba)


include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadKEncExpr_ok (idOf : Party → IdentityKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (slotLiftE hw0 C encT (aeadKEncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (20000 * ℓ + 2 ^ 27) :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.sessOK_mono_siteD
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).hfin
    (W₁ := slotSiteD ℓ Pt C encT w hw0 n)
    (W₂ := (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).siteD)
    (slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE_aeadKEncExpr_ok_tight
      (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n) hWin ⟨Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadREncExpr_ok (idOf : Party → IdentityKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (slotLiftE hw0 C encT (aeadREncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (20000 * ℓ + 2 ^ 28) :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.sessOK_mono_siteD
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).hfin
    (W₁ := slotSiteD ℓ Pt C encT w hw0 n)
    (W₂ := (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).siteD)
    (slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE_aeadREncExpr_ok_tight
      (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n) hWin ⟨Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadKDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (slotLiftE hw0 C encT (aeadKDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.sessOK_mono_siteD
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).hfin
    (W₁ := slotSiteD ℓ Pt C encT w hw0 n)
    (W₂ := (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).siteD)
    (slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE_aeadKDecExpr_ok_tight
      (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n) hWin ⟨Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf cap hcap)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_aeadRDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (slotLiftE hw0 C encT (aeadRDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 27) :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.sessOK_mono_siteD
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).hfin
    (W₁ := slotSiteD ℓ Pt C encT w hw0 n)
    (W₂ := (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n).siteD)
    (slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE_aeadRDecExpr_ok_tight
      (Computational.Proofs.WordRAM.Session.FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n) hWin ⟨Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt, hPtLe, hPtEq⟩ hℓ hW idOf cap hcap)

end ConcreteMacros

end Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
