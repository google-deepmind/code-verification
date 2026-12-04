/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Symbolic `CostPoly` Evaluator & Closed Phase/Arm Polynomial Certificates for `Auth.int` (`PqCanonAuthIntExactXBase`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp B Comp Expr Iface Ops PB Sig Ty Var bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT RSF ahsBase ahsfHybrid authHybridStateFixedTy
  authRespTy bindV fhstSetBase idealShadowTy letV liftPrimComp recvQTy sendQTy stUpd v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmFinishC hmInitCK hmPreHTy hmStTy muStTy)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac castLegacySamp compRename embedTy
  exprRename mapComp mapExpr mapOpExpr mapSamp tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop
  avlHeightCap avlInsertAtPathC avlMkE avlPathItemTy avlRebalanceStepE avlSearchB192C
  avlSearchPair32C avlShapeTy avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authFixedAtomicTy corruptFixedKB emptyRoBothAvlE
  fixedHasWonE fixedRoCacheE fixedRootRoCacheE fixedSetRoCacheE fixedSetRootRoCacheE
  genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1 liftExpr2 listHeadOptE registerFixedKB
  roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy roRootFixedShadowArmC
  roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC syncRoHeadB192C
  syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmSendKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (hmBaseArmC
  hmPostRunC hmRebuildE liftPrfHmac1 prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindInitC shA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT canonAuthPTagQuery canonPrfHmacC
  canonPrfHmacQuery castPB tightWidths widenAeadDom widenDmkDom widenPBE widenSigDom
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (cwTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (hmArm1 hmArm10 hmArm11 hmArm12
  hmArm2 hmArm3 hmArm4 hmArm5 hmArm6 hmArm7 hmArm8 hmArm9 hmOnlineArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB tightPrfHmacExactB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG pqECNatPrfHmacG
  pqECNatReSampG_queryX_bits_le)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecPrimQuery instBitCodecPrfHmacQuery)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqPrfHmacQuerySer)

/-! ## §1. Worst-Case Parameter Ceilings, Tightened `qWt`, & `canonPrfHmacC` Bridge -/

@[expose] def W0_max : Nat := 116508
@[expose] def B0_worst : Nat := 2183016
@[expose] def B0_fin : Nat := 1086508
@[expose] def Bfix_max : Nat := 146508
@[expose] def Bmk_max : Nat := 14563
@[expose] def Bad_worst : Nat := 1081508
@[expose] def Bpend_arg_max : Nat := 132508

@[expose] def cwStep : AtomicPureOp → Nat := cwTightB true W0_max B0_worst
@[expose] def cwFin  : AtomicPureOp → Nat := cwTightB true W0_max B0_fin

@[expose] def qWt (B_arg B_ad : Nat) (g : pqPrfHmacIface.Tag) : Nat :=
  match g with
  | .inl (.inr (.spqrInitSend _ _)) => 571000000
  | .inl (.inr (.spqrInitRecv _ _)) => 441 * W0_max + 571000000
  | .inl (.inr (.aeadEnc _ _ _)) | .inl (.inr (.aeadDec _ _ _)) =>
      441 * B_ad + 441 * (3 * Bmk_max + W0_max) + 571000000
  | .inl (.inr (.deriveMsgKeys _)) =>
      441 * (Bfix_max + Nat.max B_ad 1081508) + 9000000
  | .inl (.inr .chainKdfSeed) | .inl (.inr .chainKdfNext) =>
      441 * 15000 + 9000000
  | .inl (.inl .x25519Base) | .inl (.inl .pow8) | .inl (.inl .sigPkGen) | .inl (.inl .x25519) =>
      441 * Bfix_max + 9000000
  | .inl (.inl .isCanonical) =>
      441 * Bfix_max + 55000
  | .inl (.inl (.sigVerify _)) =>
      1323 * Bfix_max + 20000
  | .inl (.inl (.sigSign _)) =>
      1323 * Bfix_max + 9000000
  | .inl (.inl (.hkdfDerive96 _)) =>
      441 * (Bfix_max + 70000) + 9000000
  | .inl (.inl .kemKeyGen) | .inl (.inl .kemEncaps) =>
      441 * (Bfix_max + 32) + 18000000
  | .inr _ =>
      441 * B_arg + 9000000
  | _ =>
      882 * Bfix_max + 9000000

theorem queryArgOK_mono {Bf1 Bf2 Bm1 Bm2 Bd1 Bd2 Ba1 Ba2 Bg1 Bg2 : Nat}
    (hf : Bf1 ≤ Bf2) (hm : Bm1 ≤ Bm2) (hd : Bd1 ≤ Bd2) (ha : Ba1 ≤ Ba2) (hg : Bg1 ≤ Bg2)
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (hq : QueryArgOK Bf1 Bm1 Bd1 Ba1 Bg1 g x) :
    QueryArgOK Bf2 Bm2 Bd2 Ba2 Bg2 g x := by
  rcases g with (t0 | fm) | m
  · cases t0 <;> dsimp only [QueryArgOK] at hq ⊢ <;> omega
  · cases fm with
    | spqrInitSend _ _ => exact hq
    | spqrInitRecv _ _ => exact ⟨hq.1, le_trans hq.2.1 hd, le_trans hq.2.2 hg⟩
    | deriveMsgKeys _ =>
      rcases x with ⟨k, _ | s⟩
      · exact ⟨le_trans hq.1 hf, trivial⟩
      · exact ⟨le_trans hq.1 hf,
          le_trans hq.2.1 (max_le_max ha (Nat.add_le_add_right hf 935000)),
          le_trans hq.2.2 hg⟩
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
      exact ⟨le_trans hq.1 hm, le_trans hq.2.1 hm, le_trans hq.2.2.1 hm,
        le_trans hq.2.2.2.1 ha, le_trans hq.2.2.2.2.1 hg,
        le_trans hq.2.2.2.2.2.1 hd, le_trans hq.2.2.2.2.2.2 hg⟩
    | rootCreateChain => exact ⟨le_trans hq.1 hf, le_trans hq.2 hf⟩
    | chainKdfSeed | chainKdfNext => exact hq
  · exact le_trans hq hg

private theorem nat_enc_le_16 (k : Nat) (hk : k ≤ 18) :
    (BitCodec.encode k).length ≤ 16 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem bytes_enc_len (bs : Bytes) :
    (@BitCodec.encode Bytes _ bs).length = 9 * bs.length + 1 :=
  bytes_encode_length bs

theorem queryX_le_qWt {w B_arg B_ad : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (harg : QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg g x) :
    (pqECNatPrfHmacG w hw0 authAnsCap).queryX g x ≤ qWt B_arg B_ad g := by
  have h0 := pqECNatReSampG_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqPrfHmacQuerySer hw0) (auPrfHmacCapG authAnsCap) g x
  dsimp only [pqECNatPrfHmacG]
  refine le_trans h0 ?_
  dsimp only [pqPrfHmacAnsBridge, Computational.Proofs.WordRAM.Native.PqAnsBridge.pqPrfHmacToQ,
    auPrfHmacCapG, authAnsCap, qWt]
  let eb (bs : Bytes) : List Bool := @BitCodec.encode Bytes _ bs
  have heb : ∀ bs : Bytes, (eb bs).length = 9 * bs.length + 1 := bytes_enc_len
  rcases g with (t0 | fm) | m
  · cases t0 with
    | x25519 =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (false :: (BitCodec.encode (0 : Nat) ++ eb a ++ eb b)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 0 (by decide)
      change (a : Bytes).length ≤ 32 at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at hb ⊢; omega
    | x25519Base =>
      change (49 * (false :: (BitCodec.encode (1 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 1 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | isCanonical =>
      change (49 * (false :: (BitCodec.encode (2 : Nat) ++ eb x)).length +
          68 * 8) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 2 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | pow8 =>
      change (49 * (false :: (BitCodec.encode (3 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 3 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | sigPkGen =>
      change (49 * (false :: (BitCodec.encode (4 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 4 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg
      dsimp only [Bfix_max] at harg ⊢; omega
    | sigSign ms =>
      rcases x with ⟨a, b, c⟩; obtain ⟨ha, hb, _, hc⟩ := harg
      change (49 * (false :: (BitCodec.encode (5 : Nat) ++ eb a ++ eb b ++ eb c)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 5 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      change (c : Bytes).length ≤ Bfix_max at hc
      dsimp only [Bfix_max] at ha hb hc ⊢; omega
    | sigVerify ms =>
      rcases x with ⟨a, b, c⟩; obtain ⟨ha, hb, _, hc⟩ := harg
      change (49 * (false :: (BitCodec.encode (6 : Nat) ++ eb a ++ eb b ++ eb c)).length +
          68 * 8) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 6 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha
      change (b : Bytes).length ≤ Bfix_max at hb
      change (c : Bytes).length ≤ Bfix_max at hc
      dsimp only [Bfix_max] at ha hb hc ⊢; omega
    | kemKeyGen =>
      change (49 * (false :: (BitCodec.encode (7 : Nat) ++ eb x)).length +
          68 * 2 ^ 18) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 7 (by decide)
      change (x : Bytes).length ≤ Bfix_max at harg; dsimp only [Bfix_max] at harg ⊢; omega
    | kemEncaps =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (false :: (BitCodec.encode (8 : Nat) ++ eb a ++ eb b)).length +
          68 * 2 ^ 18) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 8 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha; change (b : Bytes).length ≤ 32 at hb
      dsimp only [Bfix_max] at ha ⊢; omega
    | kemDecaps =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (false :: (BitCodec.encode (9 : Nat) ++ eb a ++ eb b)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 9 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha; change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at ha hb ⊢; omega
    | hkdfDerive96 mh =>
      obtain ⟨ha, _⟩ := harg
      change (49 * (false :: (BitCodec.encode (10 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 10 (by decide)
      change (x : Bytes).length ≤ Bfix_max + 70000 at ha; dsimp only [Bfix_max] at ha ⊢; omega
  · cases fm with
    | rootCreateChain =>
      rcases x with ⟨a, b⟩; obtain ⟨ha, hb⟩ := harg
      change (49 * (false :: (BitCodec.encode (11 : Nat) ++ eb a ++ eb b)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 11 (by decide)
      change (a : Bytes).length ≤ Bfix_max at ha; change (b : Bytes).length ≤ Bfix_max at hb
      dsimp only [Bfix_max] at ha hb ⊢; omega
    | chainKdfSeed =>
      change (49 * (false :: (BitCodec.encode (12 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 12 (by decide)
      change (x : Bytes).length ≤ 15000 at harg; omega
    | chainKdfNext =>
      change (49 * (false :: (BitCodec.encode (13 : Nat) ++ eb x)).length +
          68 * 2 ^ 17) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 13 (by decide)
      change (x : Bytes).length ≤ 15000 at harg; omega
    | spqrInitSend p c =>
      rcases x with ⟨k, r⟩; obtain ⟨hk, hr⟩ := harg
      change (49 * (false :: (BitCodec.encode (14 : Nat) ++ eb k ++ eb r)).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 14 (by decide)
      change (k : Bytes).length ≤ 32 at hk; change (r : Bytes).length ≤ 32 at hr; omega
    | spqrInitRecv p c =>
      rcases x with ⟨k, msg⟩; obtain ⟨hk, hm, _⟩ := harg
      change (49 * (false :: (BitCodec.encode (15 : Nat) ++ eb k ++ eb msg)).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      have ht := nat_enc_le_16 15 (by decide)
      change (k : Bytes).length ≤ 32 at hk; change (msg : Bytes).length ≤ W0_max at hm
      dsimp only [W0_max] at hm ⊢; omega
    | deriveMsgKeys s =>
      rcases x with ⟨k, salt?⟩; obtain ⟨hk, hs⟩ := harg
      have ht := nat_enc_le_16 16 (by decide)
      change (k : Bytes).length ≤ Bfix_max at hk
      cases salt? with
      | none =>
        have hn : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl
        change (49 * (false :: (BitCodec.encode (16 : Nat) ++ eb k ++
            BitCodec.encode (none : Option Bytes))).length + 68 * 2 ^ 17) + w + 14306 ≤ _
        simp only [List.length_cons, List.length_append, heb, hn]
        dsimp only [Bfix_max] at hk ⊢; omega
      | some sl =>
        obtain ⟨hsl, _⟩ := hs
        change (49 * (false :: (BitCodec.encode (16 : Nat) ++ eb k ++
            (true :: eb sl))).length + 68 * 2 ^ 17) + w + 14306 ≤ _
        simp only [List.length_cons, List.length_append, heb]
        change (sl : Bytes).length ≤ Nat.max B_ad 1081508 at hsl
        dsimp only [Bfix_max] at hk ⊢; omega
    | aeadEnc a m c =>
      rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
      obtain ⟨hck, hmk, hiv, had, _, hpt, _⟩ := harg
      have ht := nat_enc_le_16 17 (by decide)
      change (49 * (false :: (BitCodec.encode (17 : Nat) ++
          (eb ck ++ eb mk ++ eb iv) ++ eb ad ++ eb pt)).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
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
      change (49 * (false :: (BitCodec.encode (18 : Nat) ++
          (eb ck ++ eb mk ++ eb iv) ++ eb ad ++ eb ct)).length +
          68 * 8388608) + w + 14306 ≤ _
      simp only [List.length_cons, List.length_append, heb]
      change (ck : Bytes).length ≤ Bmk_max at hck
      change (mk : Bytes).length ≤ Bmk_max at hmk
      change (iv : Bytes).length ≤ Bmk_max at hiv
      change (ad : Bytes).length ≤ B_ad at had
      change (ct : Bytes).length ≤ W0_max at hct
      dsimp only [Bmk_max, W0_max] at hck hmk hiv hct ⊢; omega
  · change (49 * (true :: @BitCodec.encode Bytes _ x).length + 68 * 2 ^ 17) + w + 14306 ≤
      441 * B_arg + 9000000
    rw [List.length_cons, bytes_enc_len x]
    change (x : Bytes).length ≤ B_arg at harg
    omega

@[expose] def queriesInExactB :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrfHmacIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => tightPrfHmacExactB g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      queriesInExactB c && queriesInExactB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesInExactB b

private theorem opCharge_castPB {cw : AtomicPureOp → Nat} {k M : ℕ+} (h : k = M)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) :
    opCharge cw (castPB h e) = opCharge cw e := by
  subst h; rfl

private theorem opCharge_widenPBE_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {k M : ℕ+} (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    opCharge cw (widenPBE k M e) ≤ opCharge cw e + 6 := by
  unfold widenPBE
  split_ifs with h hlt
  · rw [opCharge_castPB]; omega
  · rw [opCharge_castPB]; dsimp only [opCharge]; have := hcw k (CanonComp.pnatSub M k hlt); omega
  · exfalso; have hne : k.val ≠ M.val := fun he => h (Subtype.ext he); omega

private theorem qWt_canonTag_eq (B_arg B_ad : Nat) (W : CanonComp.CanonWidths) :
    (∀ m, qWt B_arg B_ad (.inl (.inl (.sigSign m))) = qWt B_arg B_ad (.inl (.inl (.sigSign W.sig)))) ∧
    (∀ m, qWt B_arg B_ad (.inl (.inl (.sigVerify m))) = qWt B_arg B_ad (.inl (.inl (.sigVerify W.sig)))) ∧
    (∀ m, qWt B_arg B_ad (.inl (.inl (.hkdfDerive96 m))) = qWt B_arg B_ad (.inl (.inl (.hkdfDerive96 W.hkdf)))) ∧
    (∀ s, qWt B_arg B_ad (.inl (.inr (.deriveMsgKeys s))) = qWt B_arg B_ad (.inl (.inr (.deriveMsgKeys W.dmk)))) ∧
    (∀ p c, qWt B_arg B_ad (.inl (.inr (.spqrInitSend p c))) = qWt B_arg B_ad (.inl (.inr (.spqrInitSend W.spqrP W.spqrC)))) ∧
    (∀ p c, qWt B_arg B_ad (.inl (.inr (.spqrInitRecv p c))) = qWt B_arg B_ad (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))) ∧
    (∀ a m c, qWt B_arg B_ad (.inl (.inr (.aeadEnc a m c))) = qWt B_arg B_ad (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))) ∧
    (∀ a c m, qWt B_arg B_ad (.inl (.inr (.aeadDec a c m))) = qWt B_arg B_ad (.inl (.inr (.aeadDec W.decA W.decC W.decM)))) ∧
    (∀ m, qWt B_arg B_ad (.inr m) = qWt B_arg B_ad (.inr W.hmac)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

private def canonWidthsOK (W : CanonComp.CanonWidths) : pqPrfHmacIface.Tag → Prop
  | .inl (.inl (.sigSign ms)) | .inl (.inl (.sigVerify ms)) => ms.val ≤ W.sig.val
  | .inl (.inl (.hkdfDerive96 mh)) => mh.val ≤ W.hkdf.val
  | .inl (.inr (.deriveMsgKeys s)) => s.val ≤ W.dmk.val
  | .inl (.inr (.spqrInitSend p c)) => W.spqrP.val ≤ p.val ∧ W.spqrC.val ≤ c.val
  | .inl (.inr (.spqrInitRecv p c)) => W.spqrP.val ≤ p.val ∧ c.val ≤ W.spqrRecvC.val
  | .inl (.inr (.aeadEnc a m c)) => a.val ≤ W.encA.val ∧ m.val ≤ W.encM.val ∧ W.encC.val ≤ c.val
  | .inl (.inr (.aeadDec a c m)) => a.val ≤ W.decA.val ∧ c.val ≤ W.decC.val ∧ W.decM.val ≤ m.val
  | .inr m => m.val ≤ W.hmac.val
  | _ => True

private theorem canonWidthsOK_tightWidths (g : pqPrfHmacIface.Tag)
    (hg : tightPrfHmacExactB g = true) : canonWidthsOK tightWidths g := by
  rcases g with (t0 | fm) | m
  · cases t0 with
    | sigSign _ | sigVerify _ | hkdfDerive96 _ =>
      dsimp only [tightPrfHmacExactB, auPTagHmExactB, canonWidthsOK] at hg ⊢
      exact of_decide_eq_true hg
    | _ => trivial
  · cases fm with
    | deriveMsgKeys _ | spqrInitSend _ _ | aeadEnc _ _ _ =>
      dsimp only [tightPrfHmacExactB, auPTagHmExactB, canonWidthsOK] at hg ⊢
      exact of_decide_eq_true hg
    | spqrInitRecv _ _ =>
      dsimp only [tightPrfHmacExactB, auPTagHmExactB, canonWidthsOK] at hg ⊢
      obtain ⟨hp, _, hc⟩ := of_decide_eq_true hg; exact ⟨hp, hc⟩
    | aeadDec _ _ _ =>
      dsimp only [tightPrfHmacExactB, auPTagHmExactB, canonWidthsOK] at hg ⊢
      obtain ⟨ha, _, hc, hm⟩ := of_decide_eq_true hg; exact ⟨ha, hc, hm⟩
    | _ => trivial
  · dsimp only [tightPrfHmacExactB, canonWidthsOK] at hg ⊢
    exact Nat.le_of_eq (of_decide_eq_true hg)

private theorem opCharge_widenSigDom_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    opCharge cw (widenSigDom m M e) ≤ opCharge cw e + 6 := by
  unfold widenSigDom; split_ifs with h
  · rcases h with rfl; dsimp only; omega
  · have hw := opCharge_widenPBE_le hcw hm
      (.fst (.snd (.var .zero)) : Expr pqAtomicOps (.prod (PBT 32) (.prod (PBT m) (PBT 64)) :: Γ) (PBT m))
    dsimp only [opCharge] at hw ⊢; omega

private theorem opCharge_widenDmkDom_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    opCharge cw (widenDmkDom s M e) ≤ opCharge cw e + 6 := by
  unfold widenDmkDom; split_ifs with h
  · rcases h with rfl; dsimp only; omega
  · have hw := opCharge_widenPBE_le hcw hs
      (.var .zero : Expr pqAtomicOps (PBT s :: .prod (PBT 32) (.opt (PBT s)) :: Γ) (PBT s))
    dsimp only [opCharge] at hw ⊢; omega

private theorem opCharge_widenSpqrRecvDom_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {c C0 : ℕ+} (hc : c.val ≤ C0.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    opCharge cw (widenSpqrRecvDom c C0 e) ≤ opCharge cw e + 6 := by
  unfold widenSpqrRecvDom; split_ifs with h
  · rcases h with rfl; dsimp only; omega
  · have hw := opCharge_widenPBE_le hcw hc
      (.snd (.var .zero) : Expr pqAtomicOps (.prod (PBT 32) (PBT c) :: Γ) (PBT c))
    dsimp only [opCharge] at hw ⊢; omega

private theorem opCharge_widenAeadDom_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {a b A0 B0 : ℕ+} (ha : a.val ≤ A0.val) (hb : b.val ≤ B0.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    opCharge cw (widenAeadDom a b A0 B0 e) ≤ opCharge cw e + 12 := by
  unfold widenAeadDom; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; dsimp only; omega
  · have hw1 := opCharge_widenPBE_le hcw ha
      (.fst (.snd (.var .zero)) :
        Expr pqAtomicOps (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)) :: Γ) (PBT a))
    have hw2 := opCharge_widenPBE_le hcw hb
      (.snd (.snd (.var .zero)) :
        Expr pqAtomicOps (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)) :: Γ) (PBT b))
    dsimp only [opCharge] at hw1 hw2 ⊢; omega

private theorem compSum_canonPrfHmacQueryW_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (swS : pqPrfHmacIface.smp.Samp → Nat) (qW : pqPrfHmacIface.Tag → Nat)
    (W : CanonComp.CanonWidths)
    (hqEq :
      (∀ m, qW (.inl (.inl (.sigSign m))) = qW (.inl (.inl (.sigSign W.sig)))) ∧
      (∀ m, qW (.inl (.inl (.sigVerify m))) = qW (.inl (.inl (.sigVerify W.sig)))) ∧
      (∀ m, qW (.inl (.inl (.hkdfDerive96 m))) = qW (.inl (.inl (.hkdfDerive96 W.hkdf)))) ∧
      (∀ s, qW (.inl (.inr (.deriveMsgKeys s))) = qW (.inl (.inr (.deriveMsgKeys W.dmk)))) ∧
      (∀ p c, qW (.inl (.inr (.spqrInitSend p c))) = qW (.inl (.inr (.spqrInitSend W.spqrP W.spqrC)))) ∧
      (∀ p c, qW (.inl (.inr (.spqrInitRecv p c))) = qW (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))) ∧
      (∀ a m c, qW (.inl (.inr (.aeadEnc a m c))) = qW (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))) ∧
      (∀ a c m, qW (.inl (.inr (.aeadDec a c m))) = qW (.inl (.inr (.aeadDec W.decA W.decC W.decM)))) ∧
      (∀ m, qW (.inr m) = qW (.inr W.hmac)))
    {Γ : List (Ty pqAtomicSig)} (g : pqPrfHmacIface.Tag)
    (hg : canonWidthsOK W g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    compSum ⟨opCharge cw, swS, qW⟩ (canonPrfHmacQuery W g e) ≤
      opCharge cw e + (qW g + 30) := by
  obtain ⟨eqS, eqV, eqH, eqD, eqIS, eqIR, eqAE, eqAD, eqM⟩ := hqEq
  rcases g with (t0 | fm) | m
  · cases t0 with
    | sigSign ms =>
      rw [eqS ms]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]
      have hw := opCharge_widenSigDom_le hcw hg e
      exact le_trans (Nat.add_le_add_right hw _) (by omega)
    | sigVerify ms =>
      rw [eqV ms]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]
      have hw := opCharge_widenSigDom_le hcw hg e
      exact le_trans (Nat.add_le_add_right hw _) (by omega)
    | hkdfDerive96 mh =>
      rw [eqH mh]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]
      have hw := opCharge_widenPBE_le hcw hg e
      exact le_trans (Nat.add_le_add_right hw _) (by omega)
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]; omega
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]; omega
    | deriveMsgKeys s =>
      rw [eqD s]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, compSum]
      have hw := opCharge_widenDmkDom_le hcw hg e
      exact le_trans (Nat.add_le_add_right hw _) (by omega)
    | spqrInitSend p c =>
      obtain ⟨hp, hc⟩ := hg
      rw [eqIS p c]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; dsimp only [compSum]; omega
      · dsimp only [compSum, opCharge]
        simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
        refine le_trans (Nat.add_le_add_left (Nat.add_le_add
          (opCharge_widenPBE_le hcw hp _) (opCharge_widenPBE_le hcw hc _)) _) ?_
        dsimp only [opCharge]; rw [Nat.add_assoc]
        exact Nat.add_le_add_left (by omega) _
    | spqrInitRecv p c =>
      obtain ⟨hp, hc⟩ := hg
      rw [eqIR p c]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      have hdom := opCharge_widenSpqrRecvDom_le hcw hc e
      split_ifs with hp'
      · rcases hp' with rfl; dsimp only [compSum]
        rw [show opCharge cw (widenSpqrRecvDom c W.spqrRecvC e) + qW (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) =
          opCharge cw (widenSpqrRecvDom c W.spqrRecvC e) + qW (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) from rfl]
        refine le_trans (Nat.add_le_add_right hdom _) ?_
        rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _
      · dsimp only [compSum, opCharge]
        simp only [Nat.zero_add, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
        refine le_trans (Nat.add_le_add
          (Nat.add_le_add_right hdom _) (opCharge_widenPBE_le hcw hp _)) ?_
        dsimp only [opCharge]; rw [Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left (by omega) _
    | aeadEnc a m c =>
      obtain ⟨ha, hm, hc⟩ := hg
      rw [eqAE a m c]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      have hdom := opCharge_widenAeadDom_le hcw ha hm e
      split_ifs with hc'
      · rcases hc' with rfl; dsimp only [compSum]
        refine le_trans (Nat.add_le_add_right hdom _) ?_
        rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _
      · dsimp only [compSum]
        refine le_trans (Nat.add_le_add
          (Nat.add_le_add_right hdom _) (opCharge_widenPBE_le hcw hc _)) ?_
        dsimp only [opCharge]; rw [Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left (by omega) _
    | aeadDec a c m =>
      obtain ⟨ha, hc, hm⟩ := hg
      rw [eqAD a c m]; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      have hdom := opCharge_widenAeadDom_le hcw ha hc e
      split_ifs with hm'
      · rcases hm' with rfl; dsimp only [compSum]
        refine le_trans (Nat.add_le_add_right hdom _) ?_
        rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _
      · dsimp only [compSum, opCharge]
        simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
        refine le_trans (Nat.add_le_add
          (Nat.add_le_add_right hdom _) (opCharge_widenPBE_le hcw hm _)) ?_
        dsimp only [opCharge]; rw [Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left (by omega) _
  · rw [eqM m]; dsimp only [canonPrfHmacQuery, compSum]
    refine le_trans (Nat.add_le_add_right (opCharge_widenPBE_le hcw hg e) _) ?_
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _

private theorem compSum_canonPrfHmacQuery_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (swS : pqPrfHmacIface.smp.Samp → Nat) (B_arg B_ad : Nat)
    {Γ : List (Ty pqAtomicSig)} (g : pqPrfHmacIface.Tag)
    (hg : tightPrfHmacExactB g = true)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    compSum ⟨opCharge cw, swS, qWt B_arg B_ad⟩ (canonPrfHmacQuery tightWidths g e) ≤
      opCharge cw e + (qWt B_arg B_ad g + 30) :=
  compSum_canonPrfHmacQueryW_le hcw swS (qWt B_arg B_ad) tightWidths
    (qWt_canonTag_eq B_arg B_ad tightWidths) g (canonWidthsOK_tightWidths g hg) e

theorem compSum_canonPrfHmacC_le {cw : AtomicPureOp → Nat}
    (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (swS : pqPrfHmacIface.smp.Samp → Nat) (B_arg B_ad : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Γ t),
      queriesInExactB c = true →
      compSum ⟨opCharge cw, swS, qWt B_arg B_ad⟩ (canonPrfHmacC tightWidths c) ≤
        compSum ⟨opCharge cw, swS, fun g => qWt B_arg B_ad g + 30⟩ c := by
  intro Γ₀ t₀ c
  induction c with
  | ret _ | sample _ _ => intro _; exact le_rfl
  | query g e =>
    intro hg; exact compSum_canonPrfHmacQuery_le hcw swS B_arg B_ad g hg e
  | bind c k ihc ihk =>
    intro h; obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact Nat.add_le_add (ihc h1) (ihk h2)
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    intro h; obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact Nat.add_le_add_left (max_le_max (ihc h1) (ihd h2)) _
  | iter n e b ih | findM n e b ih | anyM n e b ih | mapM n e b ih =>
    intro h; exact Nat.add_le_add_left (Nat.mul_le_mul_left n (ih h)) _
  | consumeFirstM K l p mk ih =>
    intro h; exact Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.add_le_add_right (ih h) _)) _
  | foldM K l z f ih =>
    intro h; exact Nat.add_le_add_left (Nat.mul_le_mul_left K (ih h)) _

theorem hmRaw_queriesInExactB (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    queriesInExactB (prfHmac1KeyKindProgH S b).init = true ∧
    queriesInExactB (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F)) = true ∧
    queriesInExactB (hmArm1 S F) = true ∧
    queriesInExactB (hmArm2 S F) = true ∧
    queriesInExactB (hmArm3 S F) = true ∧
    queriesInExactB (hmArm4 S F) = true ∧
    queriesInExactB (hmArm5 S F) = true ∧
    queriesInExactB (hmArm6 S F) = true ∧
    queriesInExactB (hmArm7 S F) = true ∧
    queriesInExactB (hmArm8 S F) = true ∧
    queriesInExactB (hmArm9 S F) = true ∧
    queriesInExactB (hmArm10 S F) = true ∧
    queriesInExactB (hmArm11 S) = true ∧
    queriesInExactB (hmArm12 S) = true := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

/-! ## §2. `mapComp tlPrfHmac` + Shadow/AVL Bridges & Closed `CostPoly` Certificates -/

@[expose] def mapOpAtom : pqxdhOps.Op → AtomicPureOp
  | .inl (.lit w bs) => .pbytesLit w bs
  | .inl (.cat m n) => .pbytesCat m n
  | .inl (.cons b w) => .pbytesCons b w
  | .inl (.widen w d) => .pbytesWiden w d
  | .inl (.takeK w k) => .pbytesTakeK w k
  | .inl (.take w) => .pbytesTake w
  | .inl (.drop w) => .pbytesDrop w
  | .inl (.len w) => .pbytesLen w
  | .inl (.eq m n) => .pbytesEq m n
  | .inl .varint => .pbVarint
  | .inr (.lit k) => .pu32Lit k
  | .inr .ofNat => .pu32OfNat
  | .inr .toNat => .pu32ToNat
  | .inr .eq => .pu32Eq

inductive PSamp5 where
  | other | bytes32 | random64 | drKey96 | msgKeys80
  deriving DecidableEq, Repr

@[expose] def psampTo5 : PSamp → PSamp5
  | .bool | .index _ => .other
  | .bytes32 => .bytes32
  | .random64 => .random64
  | .drKey96 => .drKey96
  | .msgKeys80 => .msgKeys80

@[expose] def legSampWt5 (cw : AtomicPureOp → Nat) : PSamp5 → Nat
  | .other => 6
  | .bytes32 => 6 + cw .bv256ToPbytes32
  | .random64 => 12 + (cw .bv256ToPbytes32 + cw .bv256ToPbytes32 + cw (.pbytesCat 32 32))
  | .drKey96 => 18 + (cw .bv256ToPbytes32 + (cw .bv256ToPbytes32 + cw .bv256ToPbytes32))
  | .msgKeys80 => 18 + (cw .bv256ToPbytes32 + (cw .bv256ToPbytes32 +
      (cw .bv128ToBytes16 + cw (.bytesToPbytes 16))))

@[expose] def tlPrfHmacTag : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → pqPrfHmacIface.Tag
  | .inl .x25519 => .inl (.inl .x25519)
  | .inl .x25519Base => .inl (.inl .x25519Base)
  | .inl .isCanonical => .inl (.inl .isCanonical)
  | .inl .pow8 => .inl (.inl .pow8)
  | .inl .sigPkGen => .inl (.inl .sigPkGen)
  | .inl (.sigSign m) => .inl (.inl (.sigSign m))
  | .inl (.sigVerify m) => .inl (.inl (.sigVerify m))
  | .inl .kemKeyGen => .inl (.inl .kemKeyGen)
  | .inl .kemEncaps => .inl (.inl .kemEncaps)
  | .inl .kemDecaps => .inl (.inl .kemDecaps)
  | .inl (.hkdfDerive96 w) => .inl (.inl (.hkdfDerive96 w))
  | .inl .rootCreateChain => .inl (.inr .rootCreateChain)
  | .inl .chainKdfSeed => .inl (.inr .chainKdfSeed)
  | .inl .chainKdfNext => .inl (.inr .chainKdfNext)
  | .inl (.spqrInitSend p c) => .inl (.inr (.spqrInitSend p c))
  | .inl (.spqrInitRecv p c) => .inl (.inr (.spqrInitRecv p c))
  | .inl (.deriveMsgKeys s) => .inl (.inr (.deriveMsgKeys s))
  | .inl (.aeadEnc a m c) => .inl (.inr (.aeadEnc a m c))
  | .inl (.aeadDec a c m) => .inl (.inr (.aeadDec a c m))
  | .inr m => .inr m

inductive RawSkel (Op Smp Tag : Type) where
  | zero
  | op (o : Op)
  | samp (s : Smp)
  | query (g : Tag)
  | add (a b : RawSkel Op Smp Tag)
  | max (a b : RawSkel Op Smp Tag)
  | loop (K : Nat) (body : RawSkel Op Smp Tag)

@[expose] def legSkelE {Smp Tag : Type} :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → RawSkel pqxdhOps.Op Smp Tag
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => .zero
  | _, _, .op o a => .add (legSkelE a) (.op o)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => legSkelE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b =>
      .add (legSkelE a) (legSkelE b)
  | _, _, .tset m i a => .add (.add (legSkelE m) (legSkelE i)) (legSkelE a)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      .add (legSkelE c) (.max (legSkelE a) (legSkelE b))
  | _, _, .findB K l q | _, _, .anyB K l q | _, _, .mapB K l q =>
      .add (legSkelE l) (.loop K (legSkelE q))
  | _, _, .foldrB K l z f =>
      .add (.add (legSkelE l) (legSkelE z)) (.loop K (legSkelE f))

abbrev LegTag := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag
abbrev LegSkel := RawSkel pqxdhOps.Op PSamp5 LegTag

@[expose] def legSkelC :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t → LegSkel
  | _, _, .ret e => legSkelE e
  | _, _, .sample s _ => .samp (psampTo5 (castLegacySamp tlPrfHmac.hsmp s))
  | _, _, .query g e => .add (legSkelE e) (.query g)
  | _, _, .bind c k => .add (legSkelC c) (legSkelC k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      .add (legSkelE b) (.max (legSkelC c) (legSkelC d))
  | _, _, .iter K e body | _, _, .findM K e body
  | _, _, .anyM K e body | _, _, .mapM K e body =>
      .add (legSkelE e) (.loop K (legSkelC body))
  | _, _, .consumeFirstM K l p mk =>
      .add (legSkelE l) (.loop K (.add (legSkelC p) (legSkelE mk)))
  | _, _, .foldM K l z f =>
      .add (.add (legSkelE l) (legSkelE z)) (.loop K (legSkelC f))

@[expose] def primSkelC :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps pqPrimIface Γ t → LegSkel
  | _, _, .ret e => legSkelE e
  | _, _, .sample s _ => .samp (psampTo5 s)
  | _, _, .query g e => .add (legSkelE e) (.query (.inl g))
  | _, _, .bind c k => .add (primSkelC c) (primSkelC k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      .add (legSkelE b) (.max (primSkelC c) (primSkelC d))
  | _, _, .iter K e body | _, _, .findM K e body
  | _, _, .anyM K e body | _, _, .mapM K e body =>
      .add (legSkelE e) (.loop K (primSkelC body))
  | _, _, .consumeFirstM K l p mk =>
      .add (legSkelE l) (.loop K (.add (primSkelC p) (legSkelE mk)))
  | _, _, .foldM K l z f =>
      .add (.add (legSkelE l) (legSkelE z)) (.loop K (primSkelC f))

@[expose] def evalRawNat {Op Smp Tag : Type} (cw : Op → Nat) (swS : Smp → Nat) (swQ : Tag → Nat) :
    RawSkel Op Smp Tag → Nat
  | .zero => 0
  | .op o => cw o
  | .samp s => swS s
  | .query g => swQ g
  | .add a b => evalRawNat cw swS swQ a + evalRawNat cw swS swQ b
  | .max a b => Nat.max (evalRawNat cw swS swQ a) (evalRawNat cw swS swQ b)
  | .loop K b => K * evalRawNat cw swS swQ b

theorem legSkelC_liftPrimComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    legSkelC (liftPrimComp c) = primSkelC c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk => dsimp only [liftPrimComp, legSkelC, primSkelC]; rw [ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      dsimp only [liftPrimComp, legSkelC, primSkelC]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [liftPrimComp, legSkelC, primSkelC]; rw [ih]

theorem opCharge_exprRename {cw : AtomicPureOp → Nat} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (f : ∀ {x}, Var Γ x → Var Δ x) (e : Expr pqAtomicOps Γ t) :
    opCharge cw (exprRename f e) = opCharge cw e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [exprRename, opCharge]; rw [ih]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb =>
      dsimp only [exprRename, opCharge]; rw [iha, ihb]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
      dsimp only [exprRename, opCharge]; rw [ihc, iha, ihb]

theorem compSum_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {cw : AtomicPureOp → Nat} {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (f : ∀ {x}, Var Γ x → Var Δ x) (c : Comp pqAtomicOps I Γ t) :
    compSum ⟨opCharge cw, swS, swQ⟩ (compRename f c) = compSum ⟨opCharge cw, swS, swQ⟩ c := by
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
      dsimp only [compRename, compSum]; rw [opCharge_exprRename]
  | bind _ _ ihc ihk => dsimp only [compRename, compSum]; rw [ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      dsimp only [compRename, compSum]; rw [opCharge_exprRename, ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      dsimp only [compRename, compSum]; rw [opCharge_exprRename, ih]
  | consumeFirstM _ _ _ _ ih =>
      dsimp only [compRename, compSum]; rw [opCharge_exprRename, ih, opCharge_exprRename]
  | foldM _ _ _ _ ih =>
      dsimp only [compRename, compSum]; rw [opCharge_exprRename, opCharge_exprRename, ih]

private theorem opCharge_mapOpExpr (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (o : pqxdhOps.Op) (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    opCharge cw (mapOpExpr o a) = opCharge cw a + cw (mapOpAtom o) := by
  rcases o with o | o <;> cases o <;> rfl

private theorem opCharge_mapExpr (cw : AtomicPureOp → Nat) {Smp Tag : Type}
    (swS : Smp → Nat) (swQ : Tag → Nat)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    opCharge cw (mapExpr e) =
      evalRawNat (fun o => cw (mapOpAtom o)) swS swQ (legSkelE e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => dsimp only [mapExpr, legSkelE, evalRawNat]; rw [opCharge_mapOpExpr, ih]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [mapExpr, opCharge, legSkelE]; exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb =>
      dsimp only [mapExpr, opCharge, legSkelE, evalRawNat]; rw [iha, ihb]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
      dsimp only [mapExpr, opCharge, legSkelE, evalRawNat]; rw [ihc, iha, ihb]

private theorem compSum_mapSamp (cw : AtomicPureOp → Nat) (swQ : pqPrfHmacIface.Tag → Nat)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (mapSamp aiPrfHmac (Γ := Γ) s) =
      legSampWt5 cw (psampTo5 s) := by
  cases s <;>
    dsimp only [mapSamp, compSum, opCharge, psampTo5, legSampWt5, aop, Expr.v0, Expr.v1, Expr.v2] <;>
    omega

private theorem compSum_mapSamp_ai (cw : AtomicPureOp → Nat) (swQ : pqPrfHmacIface.Tag → Nat)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (mapSamp aiPrfHmac (Γ := Γ) s) = legSampWt5 cw (psampTo5 s) :=
  compSum_mapSamp cw swQ s

private theorem compSum_tlPrfHmac_mapQuery (cw : AtomicPureOp → Nat)
    (swQ : pqPrfHmacIface.Tag → Nat) {Γ : List (Ty pqAtomicSig)}
    (g : LegTag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g))) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (tlPrfHmac.mapQuery g e) =
      opCharge cw e + swQ (tlPrfHmacTag g) := by
  rcases g with t | m
  · cases t <;> rfl
  · rfl

theorem compSum_mapComp_tlPrfHmac (cw : AtomicPureOp → Nat)
    (swQ : pqPrfHmacIface.Tag → Nat)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (mapComp tlPrfHmac c) =
      evalRawNat (fun o => cw (mapOpAtom o)) (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g))
        (legSkelC c) := by
  induction c with
  | ret e => exact opCharge_mapExpr cw _ _ e
  | sample s _ =>
    exact compSum_mapSamp cw swQ (castLegacySamp tlPrfHmac.hsmp s)
  | query g e =>
    dsimp only [mapComp, legSkelC, evalRawNat]
    rw [compSum_tlPrfHmac_mapQuery, opCharge_mapExpr]
  | bind _ _ ihc ihk => dsimp only [mapComp, compSum, legSkelC, evalRawNat]; rw [ihc, ihk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    dsimp only [mapComp, compSum, legSkelC, evalRawNat]
    rw [opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) b, ihc, ihd]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [mapComp, compSum, legSkelC, evalRawNat]
    rw [opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) e, ih]
  | consumeFirstM _ l _ mk ih =>
    dsimp only [mapComp, compSum, legSkelC, evalRawNat]
    rw [opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) l, ih,
        opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) mk]
  | foldM _ l z _ ih =>
    dsimp only [mapComp, compSum, legSkelC, evalRawNat]
    rw [opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) l,
        opCharge_mapExpr cw (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g)) z, ih]

@[expose] def noOpsLegE :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpsLegE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => noOpsLegE a && noOpsLegE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => noOpsLegE c && noOpsLegE a && noOpsLegE b

private theorem evalRawNat_legSkelE_zero {cw : pqxdhOps.Op → Nat} {Smp Tag : Type}
    {swS : Smp → Nat} {swQ : Tag → Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (h : noOpsLegE e = true) :
    evalRawNat cw swS swQ (legSkelE e) = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => exact Bool.noConfusion h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      dsimp only [legSkelE, evalRawNat]; rw [iha h1, ihb h2]
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      dsimp only [legSkelE, evalRawNat]; rw [iha h1, ihb h2, Nat.mul_zero]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      dsimp only [legSkelE, evalRawNat]; rw [ihc h1, iha h2, ihb h3]; rfl
  | tset _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      dsimp only [legSkelE, evalRawNat]; rw [ihc h1, iha h2, ihb h3]
  | foldrB _ _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      dsimp only [legSkelE, evalRawNat]; rw [ihc h1, iha h2, ihb h3, Nat.mul_zero]

theorem opCharge_mapExpr_zero_of_noOpsLegE (cw : AtomicPureOp → Nat)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t)
    (h : noOpsLegE e = true) : opCharge cw (mapExpr e) = 0 := by
  rw [opCharge_mapExpr cw (fun _ : Unit => 0) (fun _ : Unit => 0),
      evalRawNat_legSkelE_zero e h]

theorem opCharge_liftExpr1_zero {cw : AtomicPureOp → Nat} {a b : Ty pqSig}
    (body : Expr pqxdhOps [a] b) (hb : noOpsLegE body = true)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cw e = 0) :
    opCharge cw (liftExpr1 body e) = 0 := by
  dsimp only [liftExpr1, opCharge]
  rw [he, opCharge_exprRename, opCharge_mapExpr cw (fun _ : Unit => 0) (fun _ : Unit => 0),
      evalRawNat_legSkelE_zero body hb]

private theorem opCharge_liftExpr2_zero {cw : AtomicPureOp → Nat} {a b c : Ty pqSig}
    (body : Expr pqxdhOps [a, b] c) (hb : noOpsLegE body = true)
    {Γ : List (Ty pqAtomicSig)} (e1 : Expr pqAtomicOps Γ (embedTy a))
    (e2 : Expr pqAtomicOps Γ (embedTy b))
    (h1 : opCharge cw e1 = 0) (h2 : opCharge cw e2 = 0) :
    opCharge cw (liftExpr2 body e1 e2) = 0 := by
  dsimp only [liftExpr2, opCharge]
  rw [h2, opCharge_exprRename, h1, opCharge_exprRename,
      opCharge_mapExpr cw (fun _ : Unit => 0) (fun _ : Unit => 0),
      evalRawNat_legSkelE_zero body hb]

theorem compSum_shadowArmC {cw : AtomicPureOp → Nat}
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: Γ) (.prod r σR)) :
    compSum ⟨opCharge cw, swS, swQ⟩ (shadowArmC (sh := sh) arm) =
      compSum ⟨opCharge cw, swS, swQ⟩ arm := by
  dsimp only [shadowArmC, compSum, opCharge]; rw [compSum_compRename]; omega

theorem compSum_shadowFstC {cw : AtomicPureOp → Nat}
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface (σR :: Γ) r) :
    compSum ⟨opCharge cw, swS, swQ⟩ (shadowFstC (sh := sh) c) =
      compSum ⟨opCharge cw, swS, swQ⟩ c := by
  dsimp only [shadowFstC, compSum, opCharge]; rw [compSum_compRename]; omega

theorem compSum_shadowInitC_nil {cw : AtomicPureOp → Nat}
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    {u σR α : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ (.prod u σR)) :
    compSum ⟨opCharge cw, swS, swQ⟩ (shadowInitC (sh := .list α) c .nil) =
      compSum ⟨opCharge cw, swS, swQ⟩ c := by
  dsimp only [shadowInitC, compSum, opCharge]; omega

theorem compSum_shadowBindC {cw : AtomicPureOp → Nat}
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR)) :
    compSum ⟨opCharge cw, swS, swQ⟩ (shadowBindC pre post) =
      compSum ⟨opCharge cw, swS, swQ⟩ pre + compSum ⟨opCharge cw, swS, swQ⟩ post := by
  dsimp only [shadowBindC, compSum, opCharge]
  rw [compSum_compRename, compSum_compRename]; omega

theorem compSum_liftPrfHmac1 {cw : AtomicPureOp → Nat}
    {swQ : pqPrfHmacIface.Tag → Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cw e = 0) :
    compSum ⟨opCharge cw, fun _ => 6, swQ⟩ (liftPrfHmac1 c e) =
      evalRawNat (fun o => cw (mapOpAtom o)) (legSampWt5 cw) (fun g => swQ (tlPrfHmacTag g))
        (legSkelC c) := by
  dsimp only [liftPrfHmac1, compSum]
  rw [he, Nat.zero_add]
  exact (compSum_compRename _ _).trans (compSum_mapComp_tlPrfHmac cw swQ c)

private theorem opCharge_avlRebalanceStepE_zero (cw : AtomicPureOp → Nat)
    {Γ : List (Ty pqAtomicSig)} :
    opCharge cw (avlRebalanceStepE (Γ := avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Γ) .v0 .v1) = 0 := by
  have hj : ∀ {Δ} (a b : Expr pqAtomicOps Δ .nat),
      opCharge cw (joinHeightE a b) =
        ((opCharge cw a + opCharge cw b) + Nat.max (opCharge cw b) (opCharge cw a)) + 0 :=
    fun _ _ => rfl
  have hn : ∀ {Δ} (s : Expr pqAtomicOps Δ _) (i : Expr pqAtomicOps Δ .nat),
      opCharge cw (nodeHeightE s i) = opCharge cw s + opCharge cw i :=
    fun _ _ => rfl
  have hm : ∀ {Δ} (l r h : Expr pqAtomicOps Δ .nat),
      opCharge cw (mkShapeNodeE l r h) = opCharge cw l + (opCharge cw r + opCharge cw h) :=
    fun _ _ _ => rfl
  simp only [avlRebalanceStepE, hj, hn, hm, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    opCharge, Nat.add_zero, Nat.max_self]

private theorem compSum_avlInsertAtPathC_zero (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V)
    (ht : opCharge cw tblE = 0) (hp : opCharge cw pathE = 0)
    (hk : opCharge cw keyE = 0) (hv : opCharge cw valE = 0) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩
      (avlInsertAtPathC cap tblE pathE keyE valE) = 0 := by
  dsimp only [avlInsertAtPathC, avlMkE, mkShapeNodeE, compSum, opCharge]
  rw [ht, hp, hk, hv, opCharge_avlRebalanceStepE_zero]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, opCharge]
  omega

private theorem compSum_avlSearchB192C_le (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)) (keyE : Expr pqAtomicOps Γ (B 192)) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩ (avlSearchB192C cap tblE keyE) ≤
      opCharge cw tblE + opCharge cw keyE +
        cw (.bytesEq 192 192) + cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  dsimp only [avlSearchB192C, compSum, opCharge, aop]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge,
    Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
  ring_nf; omega

private theorem compSum_avlSearchPair32C_le (cw : AtomicPureOp → Nat)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {swS : I.smp.Samp → Nat} {swQ : I.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32))) :
    compSum (I := I) ⟨opCharge cw, swS, swQ⟩ (avlSearchPair32C cap tblE keyE) ≤
      opCharge cw tblE + opCharge cw keyE +
        2 * cw (.bytesEq 32 32) +
        (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  dsimp only [avlSearchPair32C, orBoolE, compSum, opCharge, aop]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge,
    Nat.add_zero, Nat.zero_add, Nat.max_self, Nat.zero_max]
  ring_nf; omega

private theorem opCharge_fixedSetRoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (hf : opCharge cw fhstE = 0) (hr : opCharge cw roE = 0) :
    opCharge cw (fixedSetRoCacheE fhstE roE) = 0 :=
  opCharge_liftExpr2_zero
    (fhstSetBase
      (Γ := [Ty.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy),
        authHybridStateFixedTy])
      (.var (.vs .vz))
      (stUpd (ahsBase (ahsfHybrid (.var (.vs .vz)))) (ro := .var .vz)))
    rfl roE fhstE hr hf

private theorem opCharge_fixedSetRootRoCacheE_zero (cw : AtomicPureOp → Nat) {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (hf : opCharge cw fhstE = 0) (hr : opCharge cw rootE = 0) :
    opCharge cw (fixedSetRootRoCacheE fhstE rootE) = 0 :=
  opCharge_liftExpr2_zero
    (fhstSetBase
      (Γ := [Ty.list (.prod (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))
        (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))),
        authHybridStateFixedTy])
      (.var (.vs .vz))
      (stUpd (ahsBase (ahsfHybrid (.var (.vs .vz)))) (root := .var .vz)))
    rfl rootE fhstE hr hf

private theorem compSum_syncRoHeadB192C_le (cw : AtomicPureOp → Nat)
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roL : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (h1 : opCharge cw roL = 0) (h2 : opCharge cw tblE = 0) :
    compSum (I := pqPrfHmacIface) ⟨opCharge cw, swS, swQ⟩ (syncRoHeadB192C cap roL tblE) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192)) +
      cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  dsimp only [syncRoHeadB192C, listHeadOptE, compSum, opCharge, aop]
  rw [h1, h2, compSum_avlInsertAtPathC_zero cw cap _ _ _ _ rfl rfl rfl rfl]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge, Nat.add_zero, Nat.zero_add, Nat.mul_zero,
    Nat.max_self, Nat.zero_max]
  refine le_trans (Nat.add_le_add_left (compSum_avlSearchB192C_le cw cap _ _) _) ?_
  simp only [opCharge, Nat.add_zero, Nat.zero_add]
  omega

private theorem compSum_syncRoHeadPair32C_le (cw : AtomicPureOp → Nat)
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rootL : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (h1 : opCharge cw rootL = 0) (h2 : opCharge cw tblE = 0) :
    compSum (I := pqPrfHmacIface) ⟨opCharge cw, swS, swQ⟩ (syncRoHeadPair32C cap rootL tblE) ≤
      (2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32)) +
      (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  dsimp only [syncRoHeadPair32C, listHeadOptE, compSum, opCharge, aop]
  rw [h1, h2, compSum_avlInsertAtPathC_zero cw cap _ _ _ _ rfl rfl rfl rfl]
  simp only [Expr.v0, Expr.v1, Expr.v2, opCharge, Nat.add_zero, Nat.zero_add, Nat.mul_zero,
    Nat.max_self, Nat.zero_max]
  refine le_trans (Nat.add_le_add_left (compSum_avlSearchPair32C_le cw cap _ _) _) ?_
  simp only [opCharge, Nat.add_zero, Nat.zero_add]
  omega

theorem compSum_syncRoBothC_le (cw : AtomicPureOp → Nat)
    {swS : pqPrfHmacIface.smp.Samp → Nat} {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roL : Expr pqAtomicOps Γ roListAtomicTy) (rootL : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roB : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : opCharge cw roL = 0) (h2 : opCharge cw rootL = 0) (h3 : opCharge cw roB = 0) :
    compSum (I := pqPrfHmacIface) ⟨opCharge cw, swS, swQ⟩ (syncRoBothC cap roL rootL roB) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) +
       2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32)) +
      (cw (.bytesLtOp 192 192) + 2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) *
        avlHeightCap cap := by
  dsimp only [syncRoBothC, compSum, opCharge]
  rw [h1, h2, h3]
  simp only [Expr.v0, Expr.v1, opCharge, Nat.zero_add, Nat.add_zero]
  refine le_trans (Nat.add_le_add
    (compSum_syncRoHeadB192C_le cw cap _ _ (by simp only [opCharge]) (by simp only [opCharge]))
    (compSum_syncRoHeadPair32C_le cw cap _ _ (by simp only [opCharge]) (by simp only [opCharge]))) ?_
  ring_nf; omega

theorem compSum_roFixedShadowArmC_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ _)
    (hf : opCharge cw fsE = 0) (hs : opCharge cw secE = 0) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (roFixedShadowArmC aiPrfHmac cap fsE secE) ≤
      (cw (.pbytesToBytes 192) + cw (.bytesEq 192 192) + legSampWt5 cw .drKey96) +
      cw (.bytesLtOp 192 192) * avlHeightCap cap := by
  have hHw : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (fixedHasWonE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  have hRc : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (fixedRoCacheE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  have hDk : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (aDrKeyAtomicE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  dsimp only [roFixedShadowArmC, roShadowStepC, compSum, opCharge, aop]
  rw [hf, hs,
      hHw _ (by simp only [Expr.v0, opCharge]),
      hRc _ (by simp only [Expr.v0, opCharge]),
      compSum_avlInsertAtPathC_zero cw cap _ _ _ _
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v1, opCharge])
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v0, opCharge]),
      compSum_mapSamp_ai cw swQ .drKey96,
      hDk _ (by simp only [Expr.v0, opCharge]),
      opCharge_fixedSetRoCacheE_zero cw _ _
        (by simp only [Expr.v1, opCharge]) (by simp only [Expr.v0, opCharge])]
  have hS := compSum_avlSearchB192C_le cw (I := aiPrfHmac.toIface) (swS := fun _ => 6) (swQ := swQ)
    cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0)) : Expr pqAtomicOps
      (roListAtomicTy.prod (roAvlTy.prod ((PB 192).prod (B 192))) ::
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authFixedShadowStTy.prod (PB 192) :: Γ) _)
  dsimp only [aNoneAtomicE, psampTo5, Expr.v0, Expr.v1, Expr.v2, Expr.v3, opCharge] at hS ⊢
  omega

theorem compSum_roRootFixedShadowArmC_le (cw : AtomicPureOp → Nat)
    {swQ : pqPrfHmacIface.Tag → Nat}
    (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ _) (inpE : Expr pqAtomicOps Γ _)
    (hf : opCharge cw fsE = 0) (hi : opCharge cw inpE = 0) :
    compSum (I := aiPrfHmac.toIface) ⟨opCharge cw, fun _ => 6, swQ⟩
      (roRootFixedShadowArmC aiPrfHmac cap fsE inpE) ≤
      (2 * cw (.pbytesToBytes 32) + 2 * cw (.bytesEq 32 32) + 2 * legSampWt5 cw .bytes32) +
      (2 * cw (.bytesLtOp 32 32) + cw (.bytesEq 32 32)) * avlHeightCap cap := by
  have hHw : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (fixedHasWonE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  have hRc : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (fixedRootRoCacheE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  have hRk : ∀ {Δ} (x : Expr pqAtomicOps Δ _), opCharge cw x = 0 → opCharge cw (aRootKdfAtomicE x) = 0 :=
    fun _ hx => opCharge_liftExpr1_zero _ rfl _ hx
  dsimp only [roRootFixedShadowArmC, roRootShadowStepC, compSum, opCharge, aop]
  rw [hf, hi,
      hHw _ (by simp only [Expr.v0, opCharge]),
      hRc _ (by simp only [Expr.v0, opCharge]),
      compSum_avlInsertAtPathC_zero cw cap _ _ _ _
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v1, opCharge])
        (by simp only [Expr.v2, opCharge]) (by simp only [Expr.v0, opCharge]),
      compSum_mapSamp_ai cw swQ .bytes32, compSum_mapSamp_ai cw swQ .bytes32,
      hRk _ (by simp only [Expr.v0, opCharge]),
      opCharge_fixedSetRootRoCacheE_zero cw _ _
        (by simp only [Expr.v1, opCharge]) (by simp only [Expr.v0, opCharge])]
  have hS := compSum_avlSearchPair32C_le cw (I := aiPrfHmac.toIface) (swS := fun _ => 6) (swQ := swQ)
    cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0)) : Expr pqAtomicOps
      (roRootListAtomicTy.prod (roRootAvlTy.prod (((PB 32).prod (PB 32)).prod ((B 32).prod (B 32)))) ::
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authFixedShadowStTy.prod ((PB 32).prod (PB 32)) :: Γ) _)
  dsimp only [aNoneAtomicE, psampTo5, Expr.v0, Expr.v1, Expr.v2, Expr.v3, opCharge] at hS ⊢
  omega

inductive FuelTag where
  | const (n : Nat)
  | mon | moff | mdh | msess | kon | kon1 | kro | kdh | ksess | kinit
  deriving DecidableEq, Repr

@[expose] def FuelTag.eval (S : Setup) (F : AuthKindFuels) (b : QueryBudget) : FuelTag → Nat
  | .const n => n
  | .mon => F.M_on
  | .moff => F.M_off
  | .mdh => F.M_dh
  | .msess => F.M_sess
  | .kon => F.K_on
  | .kon1 => F.K_on1
  | .kro => F.K_ro
  | .kdh => min F.K_on S.N_dh
  | .ksess => min F.K_on S.N_sess_tot
  | .kinit => bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot)

inductive SymSkel (Op Smp Tag : Type) where
  | zero
  | op (o : Op)
  | samp (s : Smp)
  | query (g : Tag)
  | add (a b : SymSkel Op Smp Tag)
  | max (a b : SymSkel Op Smp Tag)
  | loop (tg : FuelTag) (body : SymSkel Op Smp Tag)

@[expose] def RawSkel.tagLoops {Op Smp Tag : Type} (tagOf : Nat → FuelTag) :
    RawSkel Op Smp Tag → SymSkel Op Smp Tag
  | .zero => .zero
  | .op o => .op o
  | .samp s => .samp s
  | .query g => .query g
  | .add a b => .add (a.tagLoops tagOf) (b.tagLoops tagOf)
  | .max a b => .max (a.tagLoops tagOf) (b.tagLoops tagOf)
  | .loop K b => .loop (tagOf K) (b.tagLoops tagOf)

@[expose] def SymSkel.instLoops {Op Smp Tag : Type} (ev : FuelTag → Nat) :
    SymSkel Op Smp Tag → RawSkel Op Smp Tag
  | .zero => .zero
  | .op o => .op o
  | .samp s => .samp s
  | .query g => .query g
  | .add a b => .add (a.instLoops ev) (b.instLoops ev)
  | .max a b => .max (a.instLoops ev) (b.instLoops ev)
  | .loop tg b => .loop (ev tg) (b.instLoops ev)

structure CostPoly where
  c0 : Nat
  cOn : Nat
  cDh : Nat
  cSess : Nat
  cRo : Nat
  cAvl : Nat
  cInit : Nat
  cOn2 : Nat
  deriving DecidableEq, Repr

@[expose] def CostPoly.zero : CostPoly := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def CostPoly.const (n : Nat) : CostPoly := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def CostPoly.add (a b : CostPoly) : CostPoly :=
  ⟨a.c0 + b.c0, a.cOn + b.cOn, a.cDh + b.cDh, a.cSess + b.cSess,
   a.cRo + b.cRo, a.cAvl + b.cAvl, a.cInit + b.cInit, a.cOn2 + b.cOn2⟩
@[expose] def CostPoly.max (a b : CostPoly) : CostPoly :=
  ⟨Max.max a.c0 b.c0, Max.max a.cOn b.cOn, Max.max a.cDh b.cDh, Max.max a.cSess b.cSess,
   Max.max a.cRo b.cRo, Max.max a.cAvl b.cAvl, Max.max a.cInit b.cInit, Max.max a.cOn2 b.cOn2⟩

@[expose] def CostPoly.mulTag (t : FuelTag) (p : CostPoly) : Bool × CostPoly :=
  let pureConst :=
    p.cOn == 0 && p.cDh == 0 && p.cSess == 0 && p.cRo == 0 &&
    p.cAvl == 0 && p.cInit == 0 && p.cOn2 == 0
  let onLin :=
    p.cDh == 0 && p.cSess == 0 && p.cRo == 0 && p.cAvl == 0 && p.cInit == 0 && p.cOn2 == 0
  match t with
  | .const n =>
      (true, ⟨n * p.c0, n * p.cOn, n * p.cDh, n * p.cSess,
              n * p.cRo, n * p.cAvl, n * p.cInit, n * p.cOn2⟩)
  | .mon | .kon => (onLin, ⟨0, p.c0, 0, 0, 0, 0, 0, p.cOn⟩)
  | .kon1 => (onLin, ⟨p.c0, p.c0 + p.cOn, 0, 0, 0, 0, 0, p.cOn⟩)
  | .mdh | .kdh => (pureConst, ⟨0, 0, p.c0, 0, 0, 0, 0, 0⟩)
  | .msess | .ksess => (pureConst, ⟨0, 0, 0, p.c0, 0, 0, 0, 0⟩)
  | .moff | .kro => (pureConst, ⟨0, 0, 0, 0, p.c0, 0, 0, 0⟩)
  | .kinit => (pureConst, ⟨0, 0, 0, 0, 0, 0, p.c0, 0⟩)

@[expose] def CostPoly.eval (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (p : CostPoly) : Nat :=
  p.c0 +
  p.cOn * F.M_on +
  p.cDh * (min F.K_on S.N_dh) +
  p.cSess * (min F.K_on S.N_sess_tot) +
  p.cRo * F.K_ro +
  p.cAvl * avlHeightCap F.K_cap +
  p.cInit * bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
  p.cOn2 * (F.M_on * F.M_on)

theorem CostPoly.eval_add (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (p q : CostPoly) :
    (p.add q).eval S F b = p.eval S F b + q.eval S F b := by
  dsimp only [CostPoly.add, CostPoly.eval]
  ring

@[expose] def evalSymPoly {Op Smp Tag : Type}
    (cw : Op → Nat) (swS : Smp → Nat) (swQ : Tag → Nat) :
    SymSkel Op Smp Tag → Bool × CostPoly
  | .zero => (true, CostPoly.zero)
  | .op o => (true, CostPoly.const (cw o))
  | .samp s => (true, CostPoly.const (swS s))
  | .query g => (true, CostPoly.const (swQ g))
  | .add a b =>
      let (ok1, p1) := evalSymPoly cw swS swQ a
      let (ok2, p2) := evalSymPoly cw swS swQ b
      (ok1 && ok2, p1.add p2)
  | .max a b =>
      let (ok1, p1) := evalSymPoly cw swS swQ a
      let (ok2, p2) := evalSymPoly cw swS swQ b
      (ok1 && ok2, p1.max p2)
  | .loop tg b =>
      let (ok1, p1) := evalSymPoly cw swS swQ b
      let (okm, pm) := CostPoly.mulTag tg p1
      (ok1 && okm, pm)

private theorem mulTag_sound (S : Setup) (b : QueryBudget) (tg : FuelTag) (p : CostPoly)
    (hok : (CostPoly.mulTag tg p).1 = true) :
    let F := AuthKindFuels.ofBudget S b
    FuelTag.eval S F b tg * p.eval S F b ≤ (CostPoly.mulTag tg p).2.eval S F b := by
  intro F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKon1 : F.K_on1 ≤ F.M_on + 1 := Nat.min_le_right _ _
  have hMdh : F.M_dh = min F.K_on S.N_dh := by rw [hKon]; rfl
  have hMsess : F.M_sess = min F.K_on S.N_sess_tot := by rw [hKon]; rfl
  have hMoff : F.M_off ≤ F.K_ro := by
    dsimp only [F, AuthKindFuels.ofBudget]
    exact le_min (Nat.min_le_right _ _) (Nat.le_add_right _ _)
  cases tg with
  | const n =>
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]; ring_nf; exact le_rfl
  | mon =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6]; ring_nf; exact le_rfl
  | kon =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [hKon, h1, h2, h3, h4, h5, h6]; ring_nf; exact le_rfl
  | kon1 =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6]
    calc F.K_on1 * (p.c0 + p.cOn * F.M_on + 0 * min F.K_on S.N_dh + 0 * min F.K_on S.N_sess_tot +
          0 * F.K_ro + 0 * avlHeightCap F.K_cap +
          0 * bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + 0 * (F.M_on * F.M_on))
      _ = F.K_on1 * (p.c0 + p.cOn * F.M_on) := by ring
      _ ≤ (F.M_on + 1) * (p.c0 + p.cOn * F.M_on) := Nat.mul_le_mul_right _ hKon1
      _ = p.c0 + (p.c0 + p.cOn) * F.M_on + 0 * min F.K_on S.N_dh + 0 * min F.K_on S.N_sess_tot +
          0 * F.K_ro + 0 * avlHeightCap F.K_cap +
          0 * bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) +
          p.cOn * (F.M_on * F.M_on) := by ring
  | mdh =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [hMdh, h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl
  | kdh =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl
  | msess =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [hMsess, h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl
  | ksess =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl
  | moff =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6, h7]
    calc F.M_off * (p.c0 + 0 * F.M_on + 0 * min F.K_on S.N_dh + 0 * min F.K_on S.N_sess_tot +
          0 * F.K_ro + 0 * avlHeightCap F.K_cap +
          0 * bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + 0 * (F.M_on * F.M_on))
      _ = p.c0 * F.M_off := by ring
      _ ≤ p.c0 * F.K_ro := Nat.mul_le_mul_left p.c0 hMoff
      _ = 0 + 0 * F.M_on + 0 * min F.K_on S.N_dh + 0 * min F.K_on S.N_sess_tot +
          p.c0 * F.K_ro + 0 * avlHeightCap F.K_cap +
          0 * bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + 0 * (F.M_on * F.M_on) := by ring
  | kro =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl
  | kinit =>
    simp only [CostPoly.mulTag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    dsimp only [FuelTag.eval, CostPoly.mulTag, CostPoly.eval]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring_nf; exact le_rfl

theorem evalSymPoly_sound {Op Smp Tag : Type}
    (cw : Op → Nat) (swS : Smp → Nat) (swQ : Tag → Nat)
    (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    ∀ (sym : SymSkel Op Smp Tag),
      (evalSymPoly cw swS swQ sym).1 = true →
      evalRawNat cw swS swQ (sym.instLoops (FuelTag.eval S F b)) ≤
        (evalSymPoly cw swS swQ sym).2.eval S F b := by
  intro F sym
  induction sym with
  | zero | op _ | samp _ | query _ =>
    intro _; dsimp only [SymSkel.instLoops, evalRawNat, evalSymPoly, CostPoly.zero,
      CostPoly.const, CostPoly.eval]; omega
  | add x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [SymSkel.instLoops, evalRawNat, evalSymPoly]
    rw [CostPoly.eval_add]
    exact Nat.add_le_add (ihx hx) (ihy hy)
  | max x y ihx ihy =>
    intro h
    obtain ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp h
    have bx := ihx hx; have by_ := ihy hy
    refine max_le (le_trans bx ?_) (le_trans by_ ?_)
    · dsimp only [evalSymPoly, CostPoly.max, CostPoly.eval]
      have := Nat.mul_le_mul_right F.M_on (le_max_left (evalSymPoly cw swS swQ x).2.cOn (evalSymPoly cw swS swQ y).2.cOn)
      have := Nat.mul_le_mul_right (min F.K_on S.N_dh) (le_max_left (evalSymPoly cw swS swQ x).2.cDh (evalSymPoly cw swS swQ y).2.cDh)
      have := Nat.mul_le_mul_right (min F.K_on S.N_sess_tot) (le_max_left (evalSymPoly cw swS swQ x).2.cSess (evalSymPoly cw swS swQ y).2.cSess)
      have := Nat.mul_le_mul_right F.K_ro (le_max_left (evalSymPoly cw swS swQ x).2.cRo (evalSymPoly cw swS swQ y).2.cRo)
      have := Nat.mul_le_mul_right (avlHeightCap F.K_cap) (le_max_left (evalSymPoly cw swS swQ x).2.cAvl (evalSymPoly cw swS swQ y).2.cAvl)
      have := Nat.mul_le_mul_right (bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot)) (le_max_left (evalSymPoly cw swS swQ x).2.cInit (evalSymPoly cw swS swQ y).2.cInit)
      have := Nat.mul_le_mul_right (F.M_on * F.M_on) (le_max_left (evalSymPoly cw swS swQ x).2.cOn2 (evalSymPoly cw swS swQ y).2.cOn2)
      have := le_max_left (evalSymPoly cw swS swQ x).2.c0 (evalSymPoly cw swS swQ y).2.c0
      omega
    · dsimp only [evalSymPoly, CostPoly.max, CostPoly.eval]
      have := Nat.mul_le_mul_right F.M_on (le_max_right (evalSymPoly cw swS swQ x).2.cOn (evalSymPoly cw swS swQ y).2.cOn)
      have := Nat.mul_le_mul_right (min F.K_on S.N_dh) (le_max_right (evalSymPoly cw swS swQ x).2.cDh (evalSymPoly cw swS swQ y).2.cDh)
      have := Nat.mul_le_mul_right (min F.K_on S.N_sess_tot) (le_max_right (evalSymPoly cw swS swQ x).2.cSess (evalSymPoly cw swS swQ y).2.cSess)
      have := Nat.mul_le_mul_right F.K_ro (le_max_right (evalSymPoly cw swS swQ x).2.cRo (evalSymPoly cw swS swQ y).2.cRo)
      have := Nat.mul_le_mul_right (avlHeightCap F.K_cap) (le_max_right (evalSymPoly cw swS swQ x).2.cAvl (evalSymPoly cw swS swQ y).2.cAvl)
      have := Nat.mul_le_mul_right (bits (min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot)) (le_max_right (evalSymPoly cw swS swQ x).2.cInit (evalSymPoly cw swS swQ y).2.cInit)
      have := Nat.mul_le_mul_right (F.M_on * F.M_on) (le_max_right (evalSymPoly cw swS swQ x).2.cOn2 (evalSymPoly cw swS swQ y).2.cOn2)
      have := le_max_right (evalSymPoly cw swS swQ x).2.c0 (evalSymPoly cw swS swQ y).2.c0
      omega
  | loop tg body ih =>
    intro h
    obtain ⟨hb, hm⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [SymSkel.instLoops, evalRawNat, evalSymPoly]
    exact le_trans (Nat.mul_le_mul_left _ (ih hb)) (mulTag_sound S b tg _ hm)

@[expose] def S_tag : Setup := ⟨17, 19, 23, 29, 31, 37⟩
@[expose] def b_tag : QueryBudget := ⟨0, 0, 524288, 524288⟩
@[expose] def F_tag : AuthKindFuels :=
  ⟨90000061, 90000062, 90000063, 90000065, 90000067, 90000071, 90000073, 128⟩

@[expose] def tagOf (n : Nat) : FuelTag :=
  if n == 90000061 then .mon
  else if n == 90000062 then .moff
  else if n == 90000063 then .mdh
  else if n == 90000065 then .msess
  else if n == 90000067 then .kon
  else if n == 90000071 then .kon1
  else if n == 90000073 then .kro
  else if n == S_tag.N_dh then .kdh
  else if n == S_tag.N_sess_tot then .ksess
  else if n == bits (min b_tag.q_total S_tag.N_send_tot + min b_tag.q_total S_tag.N_recv_tot) then .kinit
  else .const n

abbrev LegSym := SymSkel pqxdhOps.Op PSamp5 LegTag

@[expose] def baseWrap {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF) :
    Comp pqxdhOps pqPrimIface [.prod authHybridStateFixedTy arg] RSF :=
  letV (.fst (.var .zero)) fun fhst =>
  letV (.snd (.var (.succ .zero))) fun x =>
  step fhst x

@[expose] def onlineWrap {arg : Ty pqSig} (K_on : ℕ)
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
      [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ muStTy → Var Γ₄ arg → Var Γ₅ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ hmPreHTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
  letV (.fst (.fst (.var .zero))) fun s =>
  letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  letV (.fst (v s)) fun jt =>
  letV (.fst (.snd (v s))) fun fhst =>
  letV (.snd (.snd (v s))) fun mst =>
  bindV (liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
  hmPostRunC K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))

@[expose] noncomputable def symLegInit : LegSym := (legSkelC (hmInitCK S_tag b_tag.q_total)).tagLoops tagOf
@[expose] noncomputable def symLegFin  : LegSym := (legSkelC (hmFinishC F_tag.K_on)).tagLoops tagOf
@[expose] noncomputable def symBase1   : LegSym := (primSkelC (baseWrap (fun fhst u => initPrin1KeyFixedKB F_tag fhst u))).tagLoops tagOf
@[expose] noncomputable def symBase2   : LegSym := (primSkelC (baseWrap (fun fhst u => corruptFixedKB F_tag fhst u))).tagLoops tagOf
@[expose] noncomputable def symBase3   : LegSym := (primSkelC (baseWrap (fun fhst x => genSpkFixedKB F_tag fhst x))).tagLoops tagOf
@[expose] noncomputable def symBase4   : LegSym := (primSkelC (baseWrap (fun fhst x => genOpkFixedKB F_tag fhst x))).tagLoops tagOf
@[expose] noncomputable def symBase12  : LegSym := (primSkelC (baseWrap (fun fhst sk => registerFixedKB fhst sk))).tagLoops tagOf

@[expose] noncomputable def symOnline5 : LegSym :=
  (legSkelC (onlineWrap (arg := sendQTy) F_tag.K_on
    (fun jt fhst mst x sh => hmSendKC S_tag F_tag.K_on F_tag.K_ro true jt fhst mst x sh))).tagLoops tagOf

@[expose] noncomputable def symOnline6 : LegSym :=
  (legSkelC (onlineWrap (arg := sendQTy) F_tag.K_on
    (fun jt fhst mst x sh => hmSendKC S_tag F_tag.K_on F_tag.K_ro false jt fhst mst x sh))).tagLoops tagOf

@[expose] noncomputable def symOnline7 : LegSym :=
  (legSkelC (onlineWrap (arg := recvQTy) F_tag.K_on
    (fun jt fhst mst x sh => hmRecvKC S_tag F_tag.K_on F_tag.K_ro true jt fhst mst x sh))).tagLoops tagOf

@[expose] noncomputable def symOnline8 : LegSym :=
  (legSkelC (onlineWrap (arg := recvQTy) F_tag.K_on
    (fun jt fhst mst x sh => hmRecvKC S_tag F_tag.K_on F_tag.K_ro false jt fhst mst x sh))).tagLoops tagOf

@[expose] def evalLegSym (cw : AtomicPureOp → Nat) (B_arg B_ad : Nat) (sym : LegSym) :
    Bool × CostPoly :=
  evalSymPoly (fun o => cw (mapOpAtom o)) (legSampWt5 cw)
    (fun g => qWt B_arg B_ad (tlPrfHmacTag g) + 30) sym

@[expose] noncomputable def rLegInit := evalLegSym cwStep B0_worst B0_worst symLegInit
@[expose] noncomputable def rLegFin  := evalLegSym cwFin Bpend_arg_max B0_fin symLegFin
@[expose] noncomputable def rBase1   := evalLegSym cwStep B0_worst Bad_worst symBase1
@[expose] noncomputable def rBase2   := evalLegSym cwStep B0_worst Bad_worst symBase2
@[expose] noncomputable def rBase3   := evalLegSym cwStep B0_worst Bad_worst symBase3
@[expose] noncomputable def rBase4   := evalLegSym cwStep B0_worst Bad_worst symBase4
@[expose] noncomputable def rOn5     := evalLegSym cwStep B0_worst Bad_worst symOnline5
@[expose] noncomputable def rOn6     := evalLegSym cwStep B0_worst Bad_worst symOnline6
@[expose] noncomputable def rOn7     := evalLegSym cwStep B0_worst Bad_worst symOnline7
@[expose] noncomputable def rOn8     := evalLegSym cwStep B0_worst Bad_worst symOnline8
@[expose] noncomputable def rBase12  := evalLegSym cwStep B0_worst Bad_worst symBase12

@[expose] def pSyncAvl : CostPoly :=
  ⟨cwStep (.pbytesToBytes 192) + cwStep (.bytesEq 192 192) +
     2 * cwStep (.pbytesToBytes 32) + 2 * cwStep (.bytesEq 32 32),
   0, 0, 0, 0,
   cwStep (.bytesLtOp 192 192) + 2 * cwStep (.bytesLtOp 32 32) + cwStep (.bytesEq 32 32),
   0, 0⟩

@[expose] def pInit  : CostPoly := ⟨616908, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pFin   : CostPoly := ⟨0, 67436058, 0, 0, 0, 0, 0, 50529925⟩
@[expose] def pArm1  : CostPoly := ⟨73611500, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pArm2  : CostPoly := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pArm3  : CostPoly := ⟨789547920, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pArm4  : CostPoly := ⟨73611500, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def pArm5  : CostPoly := ⟨7238243839, 61176769, 517555566, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pArm6  : CostPoly := ⟨7238243839, 61176769, 517555566, 0, 1041527, 30495915, 0, 0⟩
@[expose] def pArm7  : CostPoly := ⟨6562350867, 238458556, 442517283, 526181211, 1041527, 30495915, 0, 0⟩
@[expose] def pArm8  : CostPoly := ⟨6562340867, 238458556, 442517283, 526181211, 1041527, 30495915, 0, 0⟩
@[expose] def pArm9  : CostPoly :=
  ⟨cwStep (.pbytesToBytes 192) + cwStep (.bytesEq 192 192) + legSampWt5 cwStep .drKey96,
   0, 0, 0, 0, cwStep (.bytesLtOp 192 192), 0, 0⟩
@[expose] def pArm10 : CostPoly :=
  ⟨2 * cwStep (.pbytesToBytes 32) + 2 * cwStep (.bytesEq 32 32) + 2 * legSampWt5 cwStep .bytes32,
   0, 0, 0, 0, 2 * cwStep (.bytesLtOp 32 32) + cwStep (.bytesEq 32 32), 0, 0⟩
@[expose] def pArm11 : CostPoly := CostPoly.zero
@[expose] def pArm12 : CostPoly := ⟨147220129, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def FuelTag.evalK (S : Setup) (kOn kRo : Nat) : FuelTag → Nat
  | .const n => n
  | .mon | .kon | .kon1 => kOn
  | .moff | .kro => kRo
  | .mdh | .kdh => min kOn S.N_dh
  | .msess | .ksess => min kOn S.N_sess_tot
  | .kinit => 0

@[expose] def FuelTag.isEvalKTag : FuelTag → Bool
  | .const _ | .kon | .kro | .kdh | .ksess => true
  | _ => false

@[expose] def SymSkel.usesOnlyEvalK {Op Smp Tag : Type} : SymSkel Op Smp Tag → Bool
  | .zero | .op _ | .samp _ | .query _ => true
  | .add a b | .max a b => a.usesOnlyEvalK && b.usesOnlyEvalK
  | .loop tg b => tg.isEvalKTag && b.usesOnlyEvalK

theorem instLoops_evalK_eq_eval {Op Smp Tag : Type} (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    ∀ (sym : SymSkel Op Smp Tag),
      sym.usesOnlyEvalK = true →
      sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) = sym.instLoops (FuelTag.eval S F b) := by
  intro F sym
  induction sym with
  | zero | op _ | samp _ | query _ => intro _; rfl
  | add _ _ iha ihb | max _ _ iha ihb =>
    intro h; obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [SymSkel.instLoops]; rw [iha h1, ihb h2]
  | loop tg body ih =>
    intro h; obtain ⟨ht, hb⟩ := (Bool.and_eq_true _ _).mp h
    cases tg <;> first
      | exact Bool.noConfusion ht
      | (dsimp only [SymSkel.instLoops, FuelTag.evalK, FuelTag.eval]; rw [ih hb])

@[expose] def checkInitPolyP (p : CostPoly) : Bool :=
  p.cOn == 0 && p.cDh == 0 && p.cSess == 0 && p.cRo == 0 && p.cAvl == 0 && p.cOn2 == 0 &&
    decide (p.c0 + 400 * p.cInit ≤ 1000000000)

@[expose] def checkFinPolyP (p : CostPoly) : Bool :=
  p.cDh == 0 && p.cSess == 0 && p.cRo == 0 && p.cAvl == 0 && p.cInit == 0 &&
    decide (p.c0 ≤ 1000000000 ∧ p.cOn + p.cOn2 ≤ 500000000)

@[expose] def checkOnlineArmPolyP (p : CostPoly) : Bool :=
  p.cInit == 0 && p.cOn2 == 0 &&
    decide (p.c0 + 2 * p.cAvl ≤ 13000000000 ∧
            p.cRo ≤ 3379200 ∧
            2 * p.cAvl ≤ 68041600 ∧
            (p.c0 + 6 * p.cAvl) + (p.cOn + p.cDh + p.cSess + p.cRo) ≤ 8000000000 ∧
            p.cOn + p.cDh + p.cSess + p.cRo ≤ 3869100000)

@[expose] def checkSendArmPolyP (p : CostPoly) : Bool :=
  p.cInit == 0 && p.cOn2 == 0 &&
    decide (p.c0 + 2 * p.cAvl ≤ 13000000000 ∧
            p.cRo ≤ 3379200 ∧
            2 * p.cAvl ≤ 68041600 ∧
            (p.c0 + 8 * p.cAvl) + 2 * (p.cOn + p.cDh + p.cSess + p.cRo) ≤ 12000000000 ∧
            p.cOn + p.cDh + p.cSess + p.cRo ≤ 2900000000)

@[expose] def checkOfflineArmPolyP (p : CostPoly) : Bool :=
  p.cOn == 0 && p.cDh == 0 && p.cSess == 0 && p.cRo == 0 && p.cInit == 0 && p.cOn2 == 0 &&
    decide (p.c0 + 2 * p.cAvl ≤ 417500000 ∧
            2 * p.cAvl ≤ 44200000 ∧
            p.c0 + 400 * p.cAvl ≤ 8000000000)

theorem hm_legSym_ok :
    (symLegInit.usesOnlyEvalK && rLegInit.1 &&
      decide (rLegInit.2.add (CostPoly.const
        (opCharge cwStep (emptyRoBothAvlE (Γ := [.prod .unit (embedTy hmStTy), .unit])))) = pInit)) = true ∧
    (symLegFin.usesOnlyEvalK && rLegFin.1 && decide (rLegFin.2 = pFin)) = true ∧
    (symBase1.usesOnlyEvalK && rBase1.1 && decide (rBase1.2 = pArm1)) = true ∧
    (symBase2.usesOnlyEvalK && rBase2.1 && decide (rBase2.2 = pArm2)) = true ∧
    (symBase3.usesOnlyEvalK && rBase3.1 && decide (rBase3.2 = pArm3)) = true ∧
    (symBase4.usesOnlyEvalK && rBase4.1 && decide (rBase4.2 = pArm4)) = true ∧
    (symOnline5.usesOnlyEvalK && rOn5.1 && decide (rOn5.2.add pSyncAvl = pArm5)) = true ∧
    (symOnline6.usesOnlyEvalK && rOn6.1 && decide (rOn6.2.add pSyncAvl = pArm6)) = true ∧
    (symOnline7.usesOnlyEvalK && rOn7.1 && decide (rOn7.2.add pSyncAvl = pArm7)) = true ∧
    (symOnline8.usesOnlyEvalK && rOn8.1 && decide (rOn8.2.add pSyncAvl = pArm8)) = true ∧
    (symBase12.usesOnlyEvalK && rBase12.1 && decide (rBase12.2 = pArm12)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem hm_poly_certs_ok :
    checkInitPolyP pInit = true ∧
    checkFinPolyP pFin = true ∧
    checkOnlineArmPolyP pArm1 = true ∧
    checkOnlineArmPolyP pArm2 = true ∧
    checkOnlineArmPolyP pArm3 = true ∧
    checkOnlineArmPolyP pArm4 = true ∧
    checkSendArmPolyP pArm5 = true ∧
    checkSendArmPolyP pArm6 = true ∧
    checkOnlineArmPolyP pArm7 = true ∧
    checkOnlineArmPolyP pArm8 = true ∧
    checkOfflineArmPolyP pArm9 = true ∧
    checkOfflineArmPolyP pArm10 = true ∧
    checkOnlineArmPolyP pArm11 = true ∧
    checkOnlineArmPolyP pArm12 = true := by
  decide


end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase
