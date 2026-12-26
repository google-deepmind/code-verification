/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric -- proof-setup: allow-public-import AstCostSpec and astCompM appear in exported flatCWeightSpec / flatVarOpQSpec / cWeight_eq_flat signatures
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core -- proof-setup: allow-public-import cWeightSpec and varOpQSpec appear in exported cWeightSpec_eq_flat / varOpQSpec_eq_flat signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceSharp -- proof-setup: allow-public-import sharpPureOpMacroLDyn / sharpPureOpWCap / sess*TagLenSharp appear in exported sharp*OpCW signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight -- proof-setup: allow-public-import cWeight appears in exported cWeight_eq_flat signature

/-!
# Shared Flattened `cWeight` / `varOpQ` / Sharp-Op Cost Tables (`DynSpkFlatCostBase`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Unifies the pre-multiplied `flatCWeightSpec`, `flatVarOpQSpec`, and `sharp*OpCW` constant
cost tables (and their pointwise equivalence bridges) shared across `DynSpkRegimeEngine`,
`DynSpkRegimeEngineDF`, `DynSpkRegimeTightClosers`, and `DynSpkRegimeTightSpk` for direct
`auto_ast` synthesis.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicGroupOp AtomicSpqrKemOp AtomicSymOp Comp Expr Iface Ops Sig
  atomicSamplers atomicSessionOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface
  liftCompEmpty liftExpr liftOpExpr zeroPqxdhPrims)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM macroLenSpec
  opWSpec qWeightSpec varCountSpec)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (addSpec astExprM_liftExpr
  cWeightForm_eq_ast cWeightSpec liftE2ESpec mapStructSpec scaleSpec varOpQSpec zipSpec)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessGrpTagLenSharp sessSpqrTagLenSharp
  sessSymTagLenSharp sharpOpMacroLDyn sharpOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)

namespace Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase

/-- Flattened `AstCostSpec` matching `cWeightSpec` with pre-multiplied constant fields. -/
@[expose] def flatCWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 2604; cUnit := 1736; cBool := 1736; cNat := fun _ => 1736; cNone := 1736; cNil := 4774
  cOp := cOpFlat
  cNot := 8680; cFst := 9114; cSnd := 9114; cInl := 12152; cInr := 12152; cSome := 12152
  cLen := 7378; cTconst := 10850; cMulK := fun _ => 8680; cDivK := fun _ => 8680; cModK := fun _ => 8680
  cAdd := 14756; cSub := 14756; cLt := 15190; cEqN := 16926; cAnd := 14756
  cPair := 18228; cCons := 22568; cTake := 18662; cTget := 21700; cLetE := 2604
  cAppendL := fun _ => 26474; cFindB := fun _ => 25606; cAnyB := fun _ => 25606; cMapB := fun _ => 27776
  cIte := 7812; cCaseOpt := 14322; cCaseSum := 22134; cTset := 38192; cFoldrB := fun _ => 78554
  cRet := 0; cBind := 2604; cCIte := 7812; cCCaseOpt := 14322; cCCaseSum := 22134
  cSample := cSFlat; cQuery := cQFlat
  cIter := fun _ => 17360; cFindM := fun _ => 25606; cAnyM := fun _ => 25606; cMapM := fun _ => 27776
  cConsumeFirstM := fun _ => 176204; cFoldM := fun _ => 30814

/-- Equivalence between `cWeightSpec` and `flatCWeightSpec` under pointwise op/sample/query tables. -/
theorem cWeightSpec_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat)
    (hOp : ∀ o, 434 * opM o + opW o = cOpFlat o)
    (hS : ∀ s, 434 * sW s = cSFlat s) (hQ : ∀ g, 434 * qW g = cQFlat g) :
    cWeightSpec I opM opW sW qW = flatCWeightSpec I cOpFlat cSFlat cQFlat := by
  have h1 : (fun o => 434 * opM o + opW o) = cOpFlat := funext hOp
  have h2 : (fun s => 434 * sW s + 0) = cSFlat := funext fun s => by rw [Nat.add_zero, hS]
  have h3 : (fun g => 434 * qW g + 0) = cQFlat := funext fun g => by rw [Nat.add_zero, hQ]
  unfold cWeightSpec addSpec scaleSpec zipSpec macroLenSpec opWSpec flatCWeightSpec
  dsimp only []; rw [h1, h2, h3]

/-- Rewrites `cWeight` into `astCompM (flatCWeightSpec ...)` for direct `auto_ast` synthesis. -/
theorem cWeight_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t} (c : Comp O I Γ t)
    (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat)
    (hOp : ∀ o, 434 * opM o + opW o = cOpFlat o)
    (hS : ∀ s, 434 * sW s = cSFlat s) (hQ : ∀ g, 434 * qW g = cQFlat g) :
    cWeight opM opW sW qW c = astCompM (flatCWeightSpec I cOpFlat cSFlat cQFlat) c := by
  dsimp only [cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat I opM opW sW qW cOpFlat cSFlat cQFlat hOp hS hQ]

/-- Flattened `AstCostSpec` matching `varOpQSpec` for variable + op + query counts. -/
@[expose] def flatVarOpQSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 1; cOp := opW; cQuery := qW

/-- Equivalence between `varOpQSpec` and `flatVarOpQSpec`. -/
theorem varOpQSpec_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (qW : I.Tag → Nat) :
    varOpQSpec I opW qW = flatVarOpQSpec I opW qW := by
  have h1 : (fun o => 0 + opW o + 0) = opW := funext fun _ => by omega
  have h2 : (fun g => 0 + 0 + qW g) = qW := funext fun _ => by omega
  unfold varOpQSpec addSpec zipSpec varCountSpec opWSpec qWeightSpec flatVarOpQSpec
  dsimp only []; rw [h1, h2]

/-- Flattened sharp `cWeight` table for pure atomic ops parameterized by fallback `f`. -/
@[expose] def sharpPureOpCWBy (f : ReductionDsl.AtomicPureOp → Nat) : ReductionDsl.AtomicPureOp → Nat
  | .bytesLit w _ => if w.val == 66 then 172132 else 52926
  | .pbytesLit _ _ => 52926
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 47544
  | p => f p

/-- Flattened sharp `cWeight` table for `AtomicPureOp` (`434 * sharpPureOpMacroLDyn + sharpPureOpWCap`). -/
@[expose] def sharpPureOpCW : ReductionDsl.AtomicPureOp → Nat :=
  sharpPureOpCWBy (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)

/-- Flattened sharp `cWeight` table for `AtomicSymOp`. -/
@[expose] def sharpSymOpCW : AtomicSymOp → Nat
  | .sessionKeyPairGen => 114576 | .aes256EncBlock | .aes256DecBlock => 140616
  | .aes256CbcDec => 157976 | .aes256CbcEnc | .sessionRootCreateChain => 166656
  | .chainStep => 170996 | .signalMsgVerifyMac => 197036 | .deriveMsgKeys => 214396
  | .signalMsgEncode => 296856 | .hmacSha256Op w => if w.val < 1024 then 227416 else 474796

/-- Flattened sharp `cWeight` table for `AtomicGroupOp`. -/
@[expose] def sharpGrpOpCW : AtomicGroupOp → Nat
  | .ptBase => 84196 | .ptLam => 92876 | .ptIsZero => 110236
  | .ptDh => 131936 | .ptEq => 136276 | _ => 144956

/-- Flattened sharp `cWeight` table for `AtomicSpqrKemOp`. -/
@[expose] def sharpSpqrOpCW : AtomicSpqrKemOp → Nat
  | .spqrV1InitOp => 131936 | .kem768ValidPk => 153636
  | .kem768Decaps | .kem768Encaps2 | .spqrNegotiateInit => 197036
  | .spqrChainNextKey | .kem768FromSeed | .kem768Encaps1 | .spqrBraidRecv => 257796
  | .spqrBraidSend => 288176 | .spqrChainFromVn => 713496 | .spqrChainAddEpoch => 1247316

private theorem sharpPureOpCWBy_eq (f : ReductionDsl.AtomicPureOp → Nat)
    (h1 : ∀ bs, f (.bytesLit 66 bs) = 172132)
    (h2 : ∀ (w : ℕ+) bs, w.val ≠ 66 → f (.bytesLit w bs) = 52926)
    (h3 : ∀ w bs, f (.pbytesLit w bs) = 52926)
    (h4 : ∀ k, f (.pu32Lit k) = 47544) (h5 : ∀ v, f (.u8Lit v) = 47544)
    (h6 : ∀ v, f (.u32Lit v) = 47544) (h7 : ∀ v, f (.u64Lit v) = 47544)
    (h8 : ∀ v, f (.bv128Lit v) = 47544) (h9 : ∀ v, f (.bv256Lit v) = 47544)
    (h10 : ∀ v, f (.bv512Lit v) = 47544) (p : ReductionDsl.AtomicPureOp) :
    f p = sharpPureOpCWBy f p := by
  cases p with
  | bytesLit w bs =>
    by_cases h66 : w.val = 66
    · have hw : w = 66 := Subtype.ext h66
      subst hw; exact h1 bs
    · rw [h2 w bs h66]
      have hb : (w.val == 66) = false := beq_false_of_ne h66
      dsimp only [sharpPureOpCWBy]; rw [hb]; rfl
  | pbytesLit w bs => exact h3 w bs
  | pu32Lit k => exact h4 k
  | u8Lit v => exact h5 v
  | u32Lit v => exact h6 v
  | u64Lit v => exact h7 v
  | bv128Lit v => exact h8 v
  | bv256Lit v => exact h9 v
  | bv512Lit v => exact h10 v
  | _ => rfl

/-- Pointwise equality equating sharp pure-op macro/work weight with `sharpPureOpCW`. -/
theorem sharpPureOpCW_eq (p : ReductionDsl.AtomicPureOp) :
    434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p =
      sharpPureOpCW p :=
  sharpPureOpCWBy_eq
    (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)
    (fun bs => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit 66 bs) = 348 := rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit 66 bs) = 21100 := rfl
      rw [h1, h2])
    (fun w bs h66 => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit w bs) = 106 := by
        unfold TightAdviceSharp.sharpPureOpMacroLDyn; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpLenTight, TightAdviceCore.isCompMFTbl0Op]; rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit w bs) = 6922 := by
        unfold TightAdviceSharp.sharpPureOpWCap; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpWTight]
      rw [h1, h2])
    (fun _ _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    p

/-- Pointwise equality equating sharp symmetric-op weight with `sharpSymOpCW`. -/
theorem sharpSymOpCW_eq (o : AtomicSymOp) :
    434 * (sessSymTagLenSharp o + 24) + 0 = sharpSymOpCW o := by
  cases o with
  | hmacSha256Op w => dsimp only [sharpSymOpCW, sessSymTagLenSharp]; split <;> rfl
  | _ => dsimp only [sharpSymOpCW, sessSymTagLenSharp]

/-- Pointwise equality equating sharp group-op weight with `sharpGrpOpCW`. -/
theorem sharpGrpOpCW_eq (o : AtomicGroupOp) :
    434 * (sessGrpTagLenSharp o + 24) + 0 = sharpGrpOpCW o := by
  cases o <;> dsimp only [sharpGrpOpCW, sessGrpTagLenSharp]

/-- Pointwise equality equating sharp SPQR-KEM-op weight with `sharpSpqrOpCW`. -/
theorem sharpSpqrOpCW_eq (o : AtomicSpqrKemOp) :
    434 * (sessSpqrTagLenSharp o + 24) + 0 = sharpSpqrOpCW o := by
  cases o <;> dsimp only [sharpSpqrOpCW, sessSpqrTagLenSharp]

/-- Arithmetic identity `434 * 224 + 0 = 97216`. -/
theorem cw_c224 : 434 * 224 + 0 = 97216 := rfl

/-- Arithmetic identity `434 * 274 + 0 = 118916`. -/
theorem cw_c274 : 434 * 274 + 0 = 118916 := rfl

/-- Arithmetic identity `434 * 324 + 0 = 140616`. -/
theorem cw_c324 : 434 * 324 + 0 = 140616 := rfl

/-- Arithmetic identity `434 * 212 = 92008`. -/
theorem cw_s212 : 434 * 212 = 92008 := rfl

/-- Arithmetic identity `434 * 87 = 37758`. -/
theorem cw_s87 : 434 * 87 = 37758 := rfl

/-- Flattened sharp `cWeight` table for `atomicSessionOps` (`434 * sharpOpMacroLDyn + sharpOpWCap`). -/
@[expose] def sharpOpCWFlat {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Nat
  | .inl (.inl (.inl (.inl p))) => sharpPureOpCW p
  | .inl (.inl (.inl (.inr (.inl _)))) => 97216
  | .inl (.inl (.inl (.inr (.inr o)))) => sharpSymOpCW o
  | .inl (.inl (.inr o)) => sharpGrpOpCW o
  | .inl (.inr (.inl _)) => 118916
  | .inl (.inr (.inr _)) => 140616
  | .inr o => sharpSpqrOpCW o

/-- Flattened sharp `cWeight` table for `atomicSamplers` (`434 * sharpSampM`). -/
@[expose] def sharpSampCWFlat {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (atomicSamplers ℓ Pt).Samp → Nat
  | .base .pt => 92008
  | _ => 37758

/-- Pointwise equality equating sharp session-op weight with `sharpOpCWFlat`. -/
theorem sharpOpCWFlat_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    434 * sharpOpMacroLDyn o + sharpOpWCap o = sharpOpCWFlat C K Dh encPt encT decT lam o := by
  rcases o with (((p | (u | o)) | o) | (u | u)) | o
  · exact sharpPureOpCW_eq p
  · exact cw_c224
  · exact sharpSymOpCW_eq o
  · exact sharpGrpOpCW_eq o
  · exact cw_c274
  · exact cw_c324
  · exact sharpSpqrOpCW_eq o

/-- Pointwise equality equating sharp sampler weight with `sharpSampCWFlat`. -/
theorem sharpSampCWFlat_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    434 * sharpSampM s = sharpSampCWFlat (ℓ := ℓ) (Pt := Pt) s := by
  cases s with
  | base b => cases b <;> first | exact cw_s212 | exact cw_s87
  | _ => exact cw_s87

section LiftEmptyE2E

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Lifted `AstCostSpec` over `emptyE2EIface I'` induced by an `atomicSessionOps` cost spec `sp`. -/
@[expose] def liftEmptyE2ESpec {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I') :
    AstCostSpec (CryptoVerification.E2E.Costed.e2eSig ℓ)
      (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (emptyE2EIface I') :=
  mapStructSpec (emptyE2EIface I') sp
    (fun o => astExprM { sp with cVar := 0 }
      (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (Γ := [_]) o (.var .zero)))
    Empty.elim Empty.elim

/-- `liftE2ESpec` and `liftEmptyE2ESpec` agree on every E2E expression `e`. -/
theorem astExprM_empty_eq_coin {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I')
    {Γ t} (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) :
    astExprM (liftE2ESpec I' hsmp sp) e =
      astExprM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' sp) e := by
  induction e <;> (
    dsimp only [astExprM]; try simp only [*]
    dsimp only [liftEmptyE2ESpec, liftE2ESpec, mapStructSpec])

/-- Evaluates `astExprM sp (liftExpr e)` via `liftEmptyE2ESpec`. -/
theorem astExprM_liftExpr_empty {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I')
    {Γ t} (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) :
    astExprM sp (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) e) =
      astExprM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' sp) e :=
  (astExprM_liftExpr hsmp sp e).trans
    (astExprM_empty_eq_coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hsmp sp e)

/-- Evaluates `astCompM sp (liftCompEmpty c)` via `liftEmptyE2ESpec`. -/
theorem astCompM_liftCompEmpty {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt)
    (sp : AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I')
    {Γ t} (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (emptyE2EIface I') Γ t) :
    astCompM sp (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) c) =
      astCompM (liftEmptyE2ESpec (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' sp) c := by
  induction c with
  | sample s _ => exact nomatch s
  | query g _ => exact nomatch g
  | _ =>
    simp only [liftCompEmpty, astCompM,
      astExprM_liftExpr_empty (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hsmp sp,
      liftEmptyE2ESpec, mapStructSpec, *]

end LiftEmptyE2E

end Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase
