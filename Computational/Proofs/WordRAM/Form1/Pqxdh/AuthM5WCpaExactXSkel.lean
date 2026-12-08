/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Audit-M5 `Auth.cpa` Symbolic Skeletons, `pqAuthPrimIface` Transfer Lemmas, & `cpaFin` Bound (`AuthM5WCpaExactXSkel`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Exports:
- `compSum_liftPrimToHmC`, `compSum_liftM5Comp1_tlAuthPrim`, `compSum_canonAuthPrimC_le`, and
  `pqAuthPrimIface` counterparts of `compSum_syncM5ShadowRespC_le` / `compSum_ro{,Root}M5ShadowArmC_le`;
- `queryX_authPrim_le_qWt` bounding `(pqECNatAuthPrimG w hw0 authAnsCap).queryX g x ≤ qWt B_arg B_ad (.inl g)`;
- Symbolic `LegSym` definitions, `kernel_rfl` skeleton proofs, concrete `CostPoly` certificates
  (`m5Cpa_legSym_ok`, `m5Cpa_poly_certs_ok`), and the direct algebraic `compSum_cpaFin_le` bound for
  `cpaM5KindFinishHC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactXSkel

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp B Comp Expr Iface PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfHmac embedTy mapComp mapSamp
  tlAuthPrim tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  emptyRoBothAvlE roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  authM5ShadowStTy finalizeAuthM5ClosedKC liftM5Comp1 roM5ShadowArmC roRootM5ShadowArmC
  syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5KindFinishC
  m5CpaChDoneLegC m5CpaInitLegC m5CpaMetaTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  cpaM5KindFinishHC m5CpaRecvClosedHC m5CpaResumeLegHC m5CpaSendPostClosedHC m5CpaSendPreClosedHC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (liftPrimToHmC liftPrimToHmC_canon
  liftPrimToHmC_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel (compSum_liftM5PrimChal1_tlPrfHmac
  compSum_roM5ShadowArmC_le compSum_roRootM5ShadowArmC_le compSum_syncM5ShadowRespC_le costPolyEqB
  pM5Base1 pM5Base12 pM5Base2 pM5Base3 pM5Base4)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (B0_fin B0_worst Bad_worst
  Bfix_max Bmk_max Bpend_arg_max CostPoly F_tag FuelTag LegSkel LegSym S_tag W0_max b_tag
  checkInitPolyP checkOfflineArmPolyP checkOnlineArmPolyP compSum_canonPrfHmacC_le
  compSum_shadowFstC cwFin cwStep evalLegSym evalRawNat legSampWt5 mapOpAtom pArm10 pArm11 pArm9
  pSyncAvl primSkelC psampTo5 qWt queriesInExactB tagOf tlPrfHmacTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG pqECNatAuthPrimG
  pqECNatReSampG_queryX_bits_le)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)

/-! ## §1. `pqAuthPrimIface` → `pqPrfHmacIface` `compSum` Transfers -/

theorem compSum_liftPrimToHmC {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : pqPrfHmacIface.Tag → Nat} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
      compSum (I := pqPrfHmacIface) ⟨opCharge cw, swS, swQ⟩ (liftPrimToHmC c) =
        compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, fun g => swQ (.inl g)⟩ c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      dsimp only [liftPrimToHmC, CanonComp.mapQueryComp, compSum]
      rw [compSum_liftPrimToHmC c, compSum_liftPrimToHmC k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [liftPrimToHmC, CanonComp.mapQueryComp, compSum]
      rw [compSum_liftPrimToHmC c, compSum_liftPrimToHmC d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftPrimToHmC, CanonComp.mapQueryComp, compSum]
      rw [compSum_liftPrimToHmC b]

private theorem liftPrimToHmC_mapSamp {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    liftPrimToHmC (mapSamp aiAuthPrim (Γ := Γ) s) = mapSamp aiPrfHmac (Γ := Γ) s := by
  cases s <;> rfl

theorem liftPrimToHmC_mapComp_tlAuthPrim :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t),
      liftPrimToHmC (mapComp tlAuthPrim c) = mapComp tlPrfHmac (liftPrimComp c)
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => liftPrimToHmC_mapSamp s
  | _, _, .query g _ => by cases g <;> rfl
  | _, _, .bind c k => by
      dsimp only [liftPrimComp, mapComp, liftPrimToHmC, CanonComp.mapQueryComp]
      rw [← liftPrimToHmC_mapComp_tlAuthPrim c, ← liftPrimToHmC_mapComp_tlAuthPrim k]
      rfl
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [liftPrimComp, mapComp, liftPrimToHmC, CanonComp.mapQueryComp]
      rw [← liftPrimToHmC_mapComp_tlAuthPrim c, ← liftPrimToHmC_mapComp_tlAuthPrim d]
      rfl
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftPrimComp, mapComp, liftPrimToHmC, CanonComp.mapQueryComp]
      rw [← liftPrimToHmC_mapComp_tlAuthPrim b]
      rfl

theorem liftPrimToHmC_liftM5Comp1_tlAuthPrim {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    liftPrimToHmC (liftM5Comp1 tlAuthPrim c e) = liftM5Comp1 tlPrfHmac (liftPrimComp c) e := by
  dsimp only [liftM5Comp1, liftPrimToHmC, CanonComp.mapQueryComp]
  change Comp.bind (.ret e) (liftPrimToHmC (Computational.Proofs.SignalPqxdh.AtomicLift.compRename _ (mapComp tlAuthPrim c))) = _
  rw [liftPrimToHmC_compRename, liftPrimToHmC_mapComp_tlAuthPrim]; rfl

theorem compSum_liftM5Comp1_tlAuthPrim {cw : AtomicPureOp → Nat}
    {swQ : pqPrfHmacIface.Tag → Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cw e = 0) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, fun _ => 6, fun g => swQ (.inl g)⟩
        (liftM5Comp1 tlAuthPrim c e) =
      evalRawNat (fun o => cw (mapOpAtom o)) (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g))
        (primSkelC c) := by
  rw [← compSum_liftPrimToHmC, liftPrimToHmC_liftM5Comp1_tlAuthPrim]
  exact compSum_liftM5PrimChal1_tlPrfHmac c e he

theorem compSum_canonAuthPrimC_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (swS : pqAuthPrimIface.smp.Samp → Nat) (B_arg B_ad : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hEx : queriesInExactB (liftPrimToHmC c) = true) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, fun g => qWt B_arg B_ad (.inl g)⟩
        (canonAuthPrimC tightWidths c) ≤
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, fun g => qWt B_arg B_ad (.inl g) + 30⟩ c := by
  rw [← compSum_liftPrimToHmC (swQ := qWt B_arg B_ad),
      ← compSum_liftPrimToHmC (swQ := fun g => qWt B_arg B_ad g + 30),
      liftPrimToHmC_canon tightWidths c]
  exact compSum_canonPrfHmacC_le hcw swS B_arg B_ad (liftPrimToHmC c) hEx

theorem compSum_shadowFstC_authPrim {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : AuthPTag → Nat} {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqAuthPrimIface (σR :: Γ) r) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC (sh := sh) c) =
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ c := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC,
    compSum, opCharge, ReductionDsl.Expr.v0]
  rw [Nat.zero_add]
  exact PqCanonAuthIntExactXBase.compSum_compRename _ _

theorem compSum_shadowArmC_authPrim {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : AuthPTag → Nat} {arg σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqAuthPrimIface (arg :: σR :: Γ) (.prod r σR)) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowArmC (sh := sh) c) =
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ c := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowArmC,
    compSum, opCharge, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2]
  rw [Nat.zero_add, Nat.add_zero]
  exact PqCanonAuthIntExactXBase.compSum_compRename _ _

theorem compSum_shadowBindC_authPrim {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : AuthPTag → Nat} {arg σR sh mid r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps pqAuthPrimIface (arg :: σR :: sh :: Γ) (.prod mid sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (mid :: arg :: σR :: Γ) (.prod r σR)) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC body post) =
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ body +
        compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ post := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC,
    compSum, opCharge, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
  rw [PqCanonAuthIntExactXBase.compSum_compRename, PqCanonAuthIntExactXBase.compSum_compRename]
  omega

theorem compSum_shadowInitC_nil_authPrim {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : AuthPTag → Nat} {rIn aIn σR sh : Ty pqAtomicSig}
    (initR : Comp pqAtomicOps pqAuthPrimIface [rIn] (.prod aIn σR))
    (sh0 : Expr pqAtomicOps [.prod aIn σR, rIn] sh) (hsh : opCharge cw sh0 = 0) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC initR sh0) =
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ initR := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC,
    compSum, opCharge, ReductionDsl.Expr.v0]
  rw [hsh]; omega

theorem compSum_syncM5ShadowRespC_authPrim_le (cw : AtomicPureOp → Nat)
    {swS : pqAuthPrimIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod _ authM5AtomicTy))
    (roB : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : opCharge cw rsmE = 0) (h2 : opCharge cw roB = 0) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, fun g => swQ (.inl g)⟩
        (syncM5ShadowRespC cap rsmE roB) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) +
       2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32)) +
      (cw (.bytesLtOp 192 192) + 2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) *
        avlHeightCap cap := by
  rw [← compSum_liftPrimToHmC]
  exact compSum_syncM5ShadowRespC_le cw cap rsmE roB h1 h2

theorem compSum_roM5ShadowArmC_authPrim_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192))
    (hm : opCharge cw msE = 0) (hs : opCharge cw secE = 0) :
    compSum (I := aiAuthPrim.toIface) ⟨opCharge cw, fun _ => 6, fun g => swQ (.inl g)⟩
        (roM5ShadowArmC aiAuthPrim false cap msE secE) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) + legSampWt5 cw .drKey96) +
      cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  rw [← compSum_liftPrimToHmC]
  exact compSum_roM5ShadowArmC_le cw cap msE secE hm hs

theorem compSum_roRootM5ShadowArmC_authPrim_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (hm : opCharge cw msE = 0) (hi : opCharge cw inpE = 0) :
    compSum (I := aiAuthPrim.toIface) ⟨opCharge cw, fun _ => 6, fun g => swQ (.inl g)⟩
        (roRootM5ShadowArmC aiAuthPrim false cap msE inpE) ≤
      (2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32) + 2 * legSampWt5 cw .bytes32) +
      (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  rw [← compSum_liftPrimToHmC]
  exact compSum_roRootM5ShadowArmC_le cw cap msE inpE hm hi

/-! ## §2. `queryX_authPrim_le_qWt` for `pqECNatAuthPrimG` -/

private theorem nat_enc_le_16 (k : Nat) (hk : k ≤ 20) : (BitCodec.encode k).length ≤ 16 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) ≤ 5 := by
    have hlt : k + 1 < 2 ^ 6 := by omega
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  omega

theorem queryX_authPrim_le_qWt {w B_arg B_ad : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (harg : QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg (.inl g) x) :
    (pqECNatAuthPrimG w hw0 authAnsCap).queryX g x ≤ qWt B_arg B_ad (.inl g) := by
  have h0 := pqECNatReSampG_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqAuthPrimQuerySer hw0) (auAuthPrimCapG authAnsCap) g x
  dsimp only [pqECNatAuthPrimG]
  refine le_trans h0 ?_
  dsimp only [pqAuthPrimAnsBridge, auAuthPrimCapG, authAnsCap, qWt]
  let eb (bs : Bytes) : List Bool := @BitCodec.encode Bytes _ bs
  have heb : ∀ bs : Bytes, (eb bs).length = 9 * bs.length + 1 := encode_bytes_len
  rcases g with t0 | fm
  · cases t0 with
    | x25519 =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (BitCodec.encode (0 : Nat) ++ eb a ++ eb b).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 0 (by decide)
      change (a : Bytes).length ≤ 32 at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at hb ⊢; omega
    | x25519Base =>
      change (49 * (BitCodec.encode (1 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 1 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | isCanonical =>
      change (49 * (BitCodec.encode (2 : Nat) ++ eb x).length +
          68 * 8) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 2 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | pow8 =>
      change (49 * (BitCodec.encode (3 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 3 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | sigPkGen =>
      change (49 * (BitCodec.encode (4 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 4 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | sigSign ms =>
      rcases x with ⟨a, b, c⟩; obtain ⟨ha, hb, _, hc⟩ := harg
      change (49 * (BitCodec.encode (5 : Nat) ++ eb a ++ eb b ++ eb c).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 5 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      change (c : Bytes).length ≤ Bfix_max at hc
      dsimp only [Bfix_max] at ha hb hc ⊢; omega
    | sigVerify ms =>
      rcases x with ⟨a, b, c⟩; obtain ⟨ha, hb, _, hc⟩ := harg
      change (49 * (BitCodec.encode (6 : Nat) ++ eb a ++ eb b ++ eb c).length +
          68 * 8) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 6 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      change (c : Bytes).length ≤ Bfix_max at hc
      dsimp only [Bfix_max] at ha hb hc ⊢; omega
    | kemKeyGen =>
      change (49 * (BitCodec.encode (7 : Nat) ++ eb x).length +
          68 * 2 ^ 18) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 7 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | kemEncaps =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (BitCodec.encode (8 : Nat) ++ eb a ++ eb b).length +
          68 * 2 ^ 18) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 8 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ 32 at hb
      dsimp only [Bfix_max] at ha ⊢; omega
    | kemDecaps =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (BitCodec.encode (9 : Nat) ++ eb a ++ eb b).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 9 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at ha hb ⊢; omega
    | hkdfDerive96 mh =>
      obtain ⟨ha, _⟩ := harg
      change (49 * (BitCodec.encode (10 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 10 (by decide)
      change (x : Bytes).length ≤ Bfix_max + 70000 at ha
      dsimp only [Bfix_max] at ha ⊢; omega
  · cases fm with
    | rootCreateChain =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (BitCodec.encode (11 : Nat) ++ eb a ++ eb b).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 11 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at ha hb ⊢; omega
    | chainKdfSeed =>
      change (49 * (BitCodec.encode (12 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 12 (by decide)
      change (x : Bytes).length ≤ 15000 at harg; omega
    | chainKdfNext =>
      change (49 * (BitCodec.encode (13 : Nat) ++ eb x).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 13 (by decide)
      change (x : Bytes).length ≤ 15000 at harg; omega
    | spqrInitSend p c =>
      rcases x with ⟨k, r⟩; obtain ⟨hk, hr⟩ := harg
      change (49 * (BitCodec.encode (14 : Nat) ++ eb k ++ eb r).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 14 (by decide)
      change (k : Bytes).length ≤ 32 at hk
      change (r : Bytes).length ≤ 32 at hr; omega
    | spqrInitRecv p c =>
      rcases x with ⟨k, msg⟩; obtain ⟨hk, hm, _⟩ := harg
      change (49 * (BitCodec.encode (15 : Nat) ++ eb k ++ eb msg).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      have ht := nat_enc_le_16 15 (by decide)
      change (k : Bytes).length ≤ 32 at hk
      change (msg : Bytes).length ≤ W0_max at hm
      dsimp only [W0_max] at hm ⊢; omega
    | deriveMsgKeys s =>
      rcases x with ⟨k, salt?⟩; obtain ⟨hk, hs⟩ := harg
      have ht := nat_enc_le_16 16 (by decide)
      change (k : Bytes).length ≤ Bfix_max at hk
      cases salt? with
      | none =>
        have hn : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl
        change (49 * (BitCodec.encode (16 : Nat) ++ eb k ++
            BitCodec.encode (none : Option Bytes)).length + 68 * 2 ^ 17) + w + 14306 ≤ _
        simp only [List.length_append, heb, hn]
        dsimp only [Bfix_max] at hk ⊢; omega
      | some sl =>
        obtain ⟨hsl, _⟩ := hs
        change (49 * (BitCodec.encode (16 : Nat) ++ eb k ++
            (true :: eb sl)).length + 68 * 2 ^ 17) + w + 14306 ≤ _
        simp only [List.length_cons, List.length_append, heb]
        change (sl : Bytes).length ≤ Nat.max B_ad 1081508 at hsl
        dsimp only [Bfix_max] at hk ⊢; omega
    | aeadEnc a m c =>
      rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
      obtain ⟨hck, hmk, hiv, had, _, hpt, _⟩ := harg
      have ht := nat_enc_le_16 17 (by decide)
      change (49 * (BitCodec.encode (17 : Nat) ++
          (eb ck ++ eb mk ++ eb iv) ++ eb ad ++ eb pt).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      change (ck : Bytes).length ≤ Bmk_max at hck
      change (mk : Bytes).length ≤ Bmk_max at hmk
      change (iv : Bytes).length ≤ Bmk_max at hiv
      change (ad : Bytes).length ≤ B_ad at had
      change (pt : Bytes).length ≤ W0_max at hpt
      dsimp only [Bmk_max, W0_max] at hck hmk hiv hpt ⊢; omega
    | aeadDec a c m =>
      rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩
      obtain ⟨hck, hmk, hiv, had, _, hct, _⟩ := harg
      have ht := nat_enc_le_16 18 (by decide)
      change (49 * (BitCodec.encode (18 : Nat) ++
          (eb ck ++ eb mk ++ eb iv) ++ eb ad ++ eb ct).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_append, heb]
      change (ck : Bytes).length ≤ Bmk_max at hck
      change (mk : Bytes).length ≤ Bmk_max at hmk
      change (iv : Bytes).length ≤ Bmk_max at hiv
      change (ad : Bytes).length ≤ B_ad at had
      change (ct : Bytes).length ≤ W0_max at hct
      dsimp only [Bmk_max, W0_max] at hck hmk hiv hct ⊢; omega

/-! ## §3. Symbolic Skeletons & Concrete `CostPoly` Certificates for `Auth.cpa` (Audit M5) -/

@[expose] noncomputable def symM5CpaInit : LegSym :=
  (primSkelC (m5CpaInitLegC S_tag b_tag.q_total)).tagLoops tagOf
@[expose] noncomputable def symM5CpaChDone : LegSym :=
  (primSkelC m5CpaChDoneLegC).tagLoops tagOf
@[expose] noncomputable def symM5CpaResume : LegSym :=
  (primSkelC m5CpaResumeLegHC).tagLoops tagOf
@[expose] noncomputable def symM5CpaSendPreT : LegSym :=
  (primSkelC (m5CpaSendPreClosedHC S_tag F_tag.K_on F_tag.K_ro true)).tagLoops tagOf
@[expose] noncomputable def symM5CpaSendPreF : LegSym :=
  (primSkelC (m5CpaSendPreClosedHC S_tag F_tag.K_on F_tag.K_ro false)).tagLoops tagOf
@[expose] noncomputable def symM5CpaSendPostT : LegSym :=
  (primSkelC (m5CpaSendPostClosedHC S_tag F_tag.K_on F_tag.K_ro true)).tagLoops tagOf
@[expose] noncomputable def symM5CpaSendPostF : LegSym :=
  (primSkelC (m5CpaSendPostClosedHC S_tag F_tag.K_on F_tag.K_ro false)).tagLoops tagOf
@[expose] noncomputable def symM5CpaRecvT : LegSym :=
  (primSkelC (m5CpaRecvClosedHC S_tag F_tag.K_on F_tag.K_ro true)).tagLoops tagOf
@[expose] noncomputable def symM5CpaRecvF : LegSym :=
  (primSkelC (m5CpaRecvClosedHC S_tag F_tag.K_on F_tag.K_ro false)).tagLoops tagOf

theorem skel_m5CpaInit (S : Setup) (qTot kOn kRo : Nat) :
    primSkelC (m5CpaInitLegC S qTot) = symM5CpaInit.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaChDone (S : Setup) (kOn kRo : Nat) :
    primSkelC m5CpaChDoneLegC = symM5CpaChDone.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaResume (S : Setup) (kOn kRo : Nat) :
    primSkelC m5CpaResumeLegHC = symM5CpaResume.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaSendPreT (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaSendPreClosedHC S kOn kRo true) =
      symM5CpaSendPreT.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaSendPreF (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaSendPreClosedHC S kOn kRo false) =
      symM5CpaSendPreF.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaSendPostT (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaSendPostClosedHC S kOn kRo true) =
      symM5CpaSendPostT.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaSendPostF (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaSendPostClosedHC S kOn kRo false) =
      symM5CpaSendPostF.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaRecvT (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaRecvClosedHC S kOn kRo true) =
      symM5CpaRecvT.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_m5CpaRecvF (S : Setup) (kOn kRo : Nat) :
    primSkelC (m5CpaRecvClosedHC S kOn kRo false) =
      symM5CpaRecvF.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

@[expose] noncomputable def rM5CpaInit     := evalLegSym cwStep B0_worst B0_worst symM5CpaInit
@[expose] noncomputable def rM5CpaChDone   := evalLegSym cwStep B0_worst Bad_worst symM5CpaChDone
@[expose] noncomputable def rM5CpaResume   := evalLegSym cwStep B0_worst Bad_worst symM5CpaResume
@[expose] noncomputable def rM5CpaSendPreT := evalLegSym cwStep B0_worst Bad_worst symM5CpaSendPreT
@[expose] noncomputable def rM5CpaSendPreF := evalLegSym cwStep B0_worst Bad_worst symM5CpaSendPreF
@[expose] noncomputable def rM5CpaSendPostT := evalLegSym cwStep B0_worst Bad_worst symM5CpaSendPostT
@[expose] noncomputable def rM5CpaSendPostF := evalLegSym cwStep B0_worst Bad_worst symM5CpaSendPostF
@[expose] noncomputable def rM5CpaRecvT    := evalLegSym cwStep B0_worst Bad_worst symM5CpaRecvT
@[expose] noncomputable def rM5CpaRecvF    := evalLegSym cwStep B0_worst Bad_worst symM5CpaRecvF

@[expose] def pM5CpaInit   : CostPoly := ⟨616908, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5CpaChDone : CostPoly := ⟨22750794, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5CpaResume : CostPoly := ⟨242629740, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pM5CpaSend   : CostPoly := ⟨5242593696, 5883870, 665346972, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pM5CpaRecvT  : CostPoly := ⟨3954694294, 876935, 1720736814, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pM5CpaRecvF  : CostPoly := ⟨3881074236, 876935, 1720736814, 0, 1041527, 30495915, 0, 0⟩

theorem m5Cpa_legSym_ok :
    (symM5CpaInit.usesOnlyEvalK && rM5CpaInit.1 &&
      costPolyEqB (rM5CpaInit.2.add (CostPoly.const
        (opCharge cwStep (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy m5CpaMetaTy)), .unit]))))) pM5CpaInit) = true ∧
    (symM5CpaChDone.usesOnlyEvalK && rM5CpaChDone.1 && costPolyEqB rM5CpaChDone.2 pM5CpaChDone) = true ∧
    (symM5CpaResume.usesOnlyEvalK && rM5CpaResume.1 && costPolyEqB rM5CpaResume.2 pM5CpaResume) = true ∧
    (symM5CpaSendPreT.usesOnlyEvalK && rM5CpaSendPreT.1 && costPolyEqB (rM5CpaSendPreT.2.add pSyncAvl) pM5CpaSend) = true ∧
    (symM5CpaSendPreF.usesOnlyEvalK && rM5CpaSendPreF.1 && costPolyEqB (rM5CpaSendPreF.2.add pSyncAvl) pM5CpaSend) = true ∧
    (symM5CpaSendPostT.usesOnlyEvalK && rM5CpaSendPostT.1 && costPolyEqB (rM5CpaSendPostT.2.add pSyncAvl) pM5CpaSend) = true ∧
    (symM5CpaSendPostF.usesOnlyEvalK && rM5CpaSendPostF.1 && costPolyEqB (rM5CpaSendPostF.2.add pSyncAvl) pM5CpaSend) = true ∧
    (symM5CpaRecvT.usesOnlyEvalK && rM5CpaRecvT.1 && costPolyEqB (rM5CpaRecvT.2.add pSyncAvl) pM5CpaRecvT) = true ∧
    (symM5CpaRecvF.usesOnlyEvalK && rM5CpaRecvF.1 && costPolyEqB (rM5CpaRecvF.2.add pSyncAvl) pM5CpaRecvF) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem m5Cpa_poly_certs_ok :
    checkInitPolyP pM5CpaInit = true ∧
    checkInitPolyP pM5CpaChDone = true ∧
    checkInitPolyP pM5CpaResume = true ∧
    checkOnlineArmPolyP pM5Base1 = true ∧
    checkOnlineArmPolyP pM5Base2 = true ∧
    checkOnlineArmPolyP pM5Base3 = true ∧
    checkOnlineArmPolyP pM5Base4 = true ∧
    checkOnlineArmPolyP pM5CpaSend = true ∧
    checkOnlineArmPolyP pM5CpaRecvT = true ∧
    checkOnlineArmPolyP pM5CpaRecvF = true ∧
    checkOfflineArmPolyP pArm9 = true ∧
    checkOfflineArmPolyP pArm10 = true ∧
    checkOnlineArmPolyP pArm11 = true ∧
    checkOnlineArmPolyP pM5Base12 = true := by
  decide

/-! ## §4. Direct Algebraic `compSum` Bound for `cpaM5KindFinishHC` -/

private def evalFinFuel (S : Setup) (kOn : Nat) : FuelTag → Nat
  | .kon => kOn
  | .kdh => min kOn S.N_dh
  | .ksess => 4 * min kOn S.N_dh
  | _ => 0

private def finMult : FuelTag → Option Nat
  | .kon => some 1
  | .kdh => some 1
  | .ksess => some 4
  | _ => none

private theorem evalFinFuel_le (S : Setup) (kOn : Nat) (t : FuelTag) {m : Nat}
    (hm : finMult t = some m) : evalFinFuel S kOn t ≤ m * kOn := by
  cases t <;> dsimp only [finMult] at hm <;> cases hm
  · dsimp only [evalFinFuel]; omega
  · dsimp only [evalFinFuel]; have := Nat.min_le_left kOn S.N_dh; omega
  · dsimp only [evalFinFuel]; have := Nat.min_le_left kOn S.N_dh; omega

private def tagOfFin (k : Nat) : FuelTag :=
  if k == F_tag.K_on then .kon
  else if k == min F_tag.K_on S_tag.N_dh then .kdh
  else if k == 4 * min F_tag.K_on S_tag.N_dh then .ksess
  else .const k

private noncomputable def evalFinSkel : LegSym → Bool × Nat × Nat × Nat
  | .zero => (true, 0, 0, 0)
  | .op o => (true, cwFin (mapOpAtom o), 0, 0)
  | .samp s => (true, legSampWt5 cwFin s, 0, 0)
  | .query g => (true, qWt Bpend_arg_max B0_fin (tlPrfHmacTag g) + 30, 0, 0)
  | .add a b =>
      let (okA, a0, a1, a2) := evalFinSkel a
      let (okB, b0, b1, b2) := evalFinSkel b
      (okA && okB, a0 + b0, a1 + b1, a2 + b2)
  | .max a b =>
      let (okA, a0, a1, a2) := evalFinSkel a
      let (okB, b0, b1, b2) := evalFinSkel b
      (okA && okB, Nat.max a0 b0, Nat.max a1 b1, Nat.max a2 b2)
  | .loop t b =>
      match finMult t with
      | some m =>
          let (okB, b0, b1, b2) := evalFinSkel b
          if okB && b2 == 0 then (true, 0, m * b0, m * b1) else (false, 0, 0, 0)
      | none => (false, 0, 0, 0)

private theorem evalFinSkel_sound (S : Setup) (kOn : Nat) :
    ∀ s, (evalFinSkel s).1 = true →
      evalRawNat (fun o => cwFin (mapOpAtom o)) (legSampWt5 cwFin)
        (fun g => qWt Bpend_arg_max B0_fin (tlPrfHmacTag g) + 30)
        (s.instLoops (evalFinFuel S kOn)) ≤
      (evalFinSkel s).2.1 + (evalFinSkel s).2.2.1 * kOn + (evalFinSkel s).2.2.2 * (kOn * kOn)
  | .zero, _ => Nat.zero_le _
  | .op _, _ => by dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops]; omega
  | .samp _, _ => by dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops]; omega
  | .query _, _ => by dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops]; omega
  | .add a b, h => by
      dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops] at h ⊢
      rcases haE : evalFinSkel a with ⟨okA, a0, a1, a2⟩
      rcases hbE : evalFinSkel b with ⟨okB, b0, b1, b2⟩
      rw [haE, hbE] at h
      dsimp only at h ⊢
      simp only [Bool.and_eq_true] at h
      have ha := evalFinSkel_sound S kOn a (by rw [haE]; exact h.1)
      have hb := evalFinSkel_sound S kOn b (by rw [hbE]; exact h.2)
      rw [haE] at ha; rw [hbE] at hb; dsimp only at ha hb
      have hlin : (a1 + b1) * kOn = a1 * kOn + b1 * kOn := Nat.add_mul _ _ _
      have hquad : (a2 + b2) * (kOn * kOn) = a2 * (kOn * kOn) + b2 * (kOn * kOn) := Nat.add_mul _ _ _
      omega
  | .max a b, h => by
      dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops] at h ⊢
      rcases haE : evalFinSkel a with ⟨okA, a0, a1, a2⟩
      rcases hbE : evalFinSkel b with ⟨okB, b0, b1, b2⟩
      rw [haE, hbE] at h
      dsimp only at h ⊢
      simp only [Bool.and_eq_true] at h
      have ha := evalFinSkel_sound S kOn a (by rw [haE]; exact h.1)
      have hb := evalFinSkel_sound S kOn b (by rw [hbE]; exact h.2)
      rw [haE] at ha; rw [hbE] at hb; dsimp only at ha hb
      have h1a := Nat.mul_le_mul_right kOn (Nat.le_max_left a1 b1)
      have h1b := Nat.mul_le_mul_right kOn (Nat.le_max_right a1 b1)
      have h2a := Nat.mul_le_mul_right (kOn * kOn) (Nat.le_max_left a2 b2)
      have h2b := Nat.mul_le_mul_right (kOn * kOn) (Nat.le_max_right a2 b2)
      change max _ _ ≤ max a0 b0 + max a1 b1 * kOn + max a2 b2 * (kOn * kOn)
      omega
  | .loop t b, h => by
      dsimp only [evalFinSkel, evalRawNat, PqCanonAuthIntExactXBase.SymSkel.instLoops] at h ⊢
      rcases hm : finMult t with _ | m
      · rw [hm] at h; cases h
      · rcases hbE : evalFinSkel b with ⟨okB, b0, b1, b2⟩
        rw [hm, hbE] at h
        dsimp only at h ⊢
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hb := evalFinSkel_sound S kOn b (by rw [hbE]; exact hcond.1)
          rw [hbE] at hb; dsimp only at hb
          rw [hcond.2, Nat.zero_mul, Nat.add_zero] at hb
          have ht := evalFinFuel_le S kOn t hm
          have hmul := Nat.mul_le_mul ht hb
          simp only [hcond.1, hcond.2, Bool.true_and, beq_self_eq_true, ↓reduceIte]
          have hEq : m * kOn * (b0 + b1 * kOn) = 0 + m * b0 * kOn + m * b1 * (kOn * kOn) := by ring
          omega
        · cases h

private noncomputable def symM5CpaFin : LegSym :=
  (primSkelC (finalizeAuthM5ClosedKC false S_tag F_tag.K_on)).tagLoops tagOfFin

private theorem skel_m5CpaFin (S : Setup) (kOn : Nat) :
    primSkelC (finalizeAuthM5ClosedKC false S kOn) =
      symM5CpaFin.instLoops (evalFinFuel S kOn) := by
  as_aux_lemma => kernel_rfl

private theorem evalFinSkel_cpaFin_ok :
    evalFinSkel symM5CpaFin = (true, 6, 368050290, 11935374) := by
  as_aux_lemma => kernel_rfl

section FinClose
attribute [local irreducible] finalizeAuthM5ClosedKC

theorem compSum_cpaFin_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let swF : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqAuthPrimIface :=
      ⟨opCharge cwFin, fun _ => 6, fun g => qWt Bpend_arg_max B0_fin (.inl g) + 30⟩
    compSum swF (cpaM5KindFinishHC S F) ≤ 380000000 * (F.M_on * (F.M_on + 1)) + 1000 := by
  intro F swF
  have h0 : compSum swF (cpaM5KindFinishHC S F) ≤
      evalRawNat (fun o => cwFin (mapOpAtom o)) (legSampWt5 cwFin)
        (fun g => qWt Bpend_arg_max B0_fin (tlPrfHmacTag g) + 30)
        (primSkelC (finalizeAuthM5ClosedKC false S F.K_on)) := by
    dsimp only [cpaM5KindFinishHC]
    rw [compSum_shadowFstC_authPrim]
    dsimp only [cpaM5KindFinishC, swF]
    exact le_of_eq (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt Bpend_arg_max B0_fin g + 30)
      (finalizeAuthM5ClosedKC false S F.K_on)
      (.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0))))) rfl)
  refine h0.trans ?_
  rw [skel_m5CpaFin S F.K_on]
  have hk : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  rw [hk]
  have hS := evalFinSkel_sound S F.M_on symM5CpaFin (by rw [evalFinSkel_cpaFin_ok])
  rw [evalFinSkel_cpaFin_ok] at hS
  dsimp only at hS
  have h3 : 380000000 * (F.M_on * (F.M_on + 1)) =
      380000000 * (F.M_on * F.M_on) + 380000000 * F.M_on := by ring
  omega

end FinClose

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactXSkel
