/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrReceiveKCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
-- proof-setup: allow-public-import (`SpqrQryOK`, `SpqrRecvQry`, `SpqrRecvKCOKStmt` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`compKindQueryCode17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`hwFour` in exported `compKindQueryCode17` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp

/-!
# Outer `DrReceiveKCOK` Glue Around `spqrRecvComp` (`HaltedKindDrReceiveKCOK`, `#67`)

Untrusted, proofs only. Exports `BqBraid17`, `spqrQryOK_braidRecv_xq17`, `drReceiveBudget17`,
`spqrRecvQry_xq17`, and `drReceiveKCOK_xq17`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps drRecvChainT ghostPartsT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpPqSt)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvConsumeOutT drRecvMsgT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt
  isDynAnsE2EOp isPow8E2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrMidWFK bLen drHooks
  drRcShpK liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK.caseOpt
  compKindQueryCode17 xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK
  SpqrRecvKCOKStmt SpqrRecvQry spqrAOp spqrAOp_tabled spqrKTag spqrRecvAddA spqrRecvBudget
  spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK spqrRecvPrepA spqrRecvResA spqrRecvSlope)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Dr (DrSymQry drConsumePureK
  drFinishPureK drGhostJoinK drGhostSplitK drGlueConstK drGlueSlope drPrePureK
  drRecvChainSetup_keok drRecvConsume_kcok drRecvFinish_keok drRecvPre_keok drSetupPureK symAOp
  symAOp_tabled symKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr (KCOK.mono
  xq17_chainStep_sharp_1024 xq17_spqrChainAddEpoch_sharp_6p1M xq17_spqrChainFromVn_sharp_6p1M
  xq17_spqrChainNextKey_sharp_1024 xq17_spqrChainNextKey_sharp_6p1M
  xq17_spqrNegotiateInit_sharp_6p1M)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp (xq17_io_op_cap_le
  xqOpK_aes256CbcDec xqOpK_signalMsgVerifyMac xqOpK_spqrBraidRecv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostSnapPartsShpW)

/-- Closed `.spqrBraidRecv` query budget at `compKindQueryCode17` for query threshold `W + 2 ^ 21`. -/
@[expose] def BqBraid17 (ℓ W : ℕ) : ℕ :=
  54 * W + 3400 * ℓ + 10602166033

/-- Sixth conjunct of `SpqrRecvQry` at `compKindQueryCode17`. -/
theorem spqrQryOK_braidRecv_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrBraidRecv (W + 2 ^ 21) (BqBraid17 ℓ W) := by
  intro W x hx
  have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (spqrAOp ℓ MP .spqrBraidRecv)
    (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl x
  rw [xqOpK_spqrBraidRecv] at h1
  dsimp only [spqrKTag] at hx ⊢
  have hm := Nat.mul_le_mul_left 54 hx
  refine ⟨?_, trivial⟩; unfold BqBraid17; omega

private def BqMac17 (ℓ W : ℕ) : ℕ := 54 * W + 3400 * ℓ + 12573457
private def BqDec17 (ℓ W : ℕ) : ℕ := 54 * W + 3400 * ℓ + 2107578

/-- Closed `compKindQueryCode17` budget of `drReceiveC`. -/
@[expose] def drReceiveBudget17 (ℓ W : ℕ) : ℕ :=
  201 * W + 10264 * ℓ + 136169165324

/-- Full 6-conjunct `SpqrRecvQry` discharged at `compKindQueryCode17`. -/
theorem spqrRecvQry_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrRecvQry S ℓ w Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ) :=
  ⟨fun x hx => ⟨xq17_spqrNegotiateInit_sharp_6p1M S ℓ w Pt MP hWin
      (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainFromVn_sharp_6p1M S ℓ w Pt MP hWin
      (spqrAOp_tabled S ℓ Pt MP .spqrChainFromVn) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainAddEpoch_sharp_6p1M S ℓ w Pt MP hWin
      (spqrAOp_tabled S ℓ Pt MP .spqrChainAddEpoch) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainNextKey_sharp_1024 S ℓ w Pt MP hWin
      (spqrAOp_tabled S ℓ Pt MP .spqrChainNextKey) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainNextKey_sharp_6p1M S ℓ w Pt MP hWin
      (spqrAOp_tabled S ℓ Pt MP .spqrChainNextKey) x hx, trivial⟩,
   spqrQryOK_braidRecv_xq17 S ℓ w Pt MP hWin⟩

private theorem xq17_small1024_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hcap : e2eOpGuardCap ℓ o = 1024) (hraw : e2eOpRawExt ℓ o 0 = 2 ^ 17)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 2048) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 12000000 := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    o ho hdynF hpowF x
  dsimp only at h1
  have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have hmul : (Computational.Proofs.WordRAM.Native.DesCost.layK
      (Computational.Proofs.WordRAM.Native.SessLay.sLay ℓ Pt _
        (Computational.Proofs.WordRAM.Native.SessAnsBridge.adm_noTbl _
          (e2eOpCod_adm MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) + 1) *
      (e2eOpGuardCap ℓ o + 1) ≤ 10001 * 1025 := by
    rw [hcap]; exact Nat.mul_le_mul_right 1025 (Nat.add_le_add_right hk 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  rw [hraw, h17] at h1; omega

private theorem drSymQry_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    DrSymQry S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) 12000000 12000000 839296 12000000 (BqMac17 ℓ) (BqDec17 ℓ) :=
  ⟨fun x hx => ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .sessionRootCreateChain)
      (symAOp_tabled S ℓ Pt MP .sessionRootCreateChain) rfl rfl rfl rfl x hx, trivial⟩,
   fun x hx => ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .sessionKeyPairGen)
      (symAOp_tabled S ℓ Pt MP .sessionKeyPairGen) rfl rfl rfl rfl x (hx.trans (by omega)), trivial⟩,
   fun x hx => ⟨xq17_chainStep_sharp_1024 S ℓ w Pt MP hWin
      (symAOp_tabled S ℓ Pt MP .chainStep) x hx, trivial⟩,
   fun x hx => ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .deriveMsgKeys)
      (symAOp_tabled S ℓ Pt MP .deriveMsgKeys) rfl rfl rfl rfl x (hx.trans (by omega)), trivial⟩,
   fun W x hx => by
     have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (symAOp ℓ MP .signalMsgVerifyMac)
       (symAOp_tabled S ℓ Pt MP .signalMsgVerifyMac) rfl x
     rw [xqOpK_signalMsgVerifyMac] at h1; dsimp only [symKTag] at hx ⊢
     have hm := Nat.mul_le_mul_left 54 hx; exact ⟨by unfold BqMac17; omega, trivial⟩,
   fun W x hx => by
     have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (symAOp ℓ MP .aes256CbcDec)
       (symAOp_tabled S ℓ Pt MP .aes256CbcDec) rfl x
     rw [xqOpK_aes256CbcDec] at h1; dsimp only [symKTag] at hx ⊢
     have hm := Nat.mul_le_mul_left 54 hx; exact ⟨by unfold BqDec17; omega, trivial⟩⟩

/-- **Closed `compKindQueryCode17` `DrReceiveKCOK`**. -/
theorem drReceiveKCOK_xq17 (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)) :
    DrReceiveKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) (drReceiveBudget17 ℓ) := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  obtain ⟨hRoot, hKpg, hCs, hDmk, hMac, hDec⟩ := drSymQry_xq17 S ℓ w Pt MP hWin
  intro epMax W_c hepFit1 hep144 hWFit Γ P e Be he
  have hepFit : Fits w epMax := lt_of_le_of_lt (Nat.le_succ epMax) hepFit1
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  let Bspqr := spqrRecvBudget 598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ) W_c
  let Bpre := drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK
  let Bset := 2 * 12000000 + 12000000 + drSetupPureK
  let Bcons := 25001 * 839296 + drConsumePureK
  let Bfin := 12000000 + BqMac17 ℓ W_c + BqDec17 ℓ W_c + drGhostJoinK + drFinishPureK
  let tIn : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)
  let tPreE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.ghostPartsT
      (.prod CryptoVerification.E2E.Costed.IdKey (drRecvMsgT ℓ))
  let tSetE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (drRatchetMidT ℓ) (drChainActiveT ℓ)
  let tConsE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
      (.list CryptoVerification.E2E.Costed.drRecvChainT)
  let tPqE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)
  dsimp only [drReceiveC, drHooks, spqrDslHooks, liftDrC, liftE2ECoinComp]
  refine KCOK.mono (KCOK.bind (Bc := Be) (Bk := Bpre + (Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin))))))
    (KCOK.ret he) ?_) (by
      dsimp only [Bspqr, Bpre, Bset, Bcons, Bfin]
      unfold drReceiveBudget17 spqrRecvBudget spqrRecvConstK spqrRecvJoinK spqrRecvGlueK
        spqrRecvResA spqrRecvAddA spqrRecvCrkA spqrRecvPrepA spqrRecvSlope BqBraid17 BqMac17
        BqDec17 drGlueSlope drGhostSplitK drGhostJoinK drPrePureK drSetupPureK
        drConsumePureK drFinishPureK
      omega)
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tPreE)
    (Qe := fun _ y => ∀ pre, y = some pre →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) pre.1 ∧
      bLen ℓ Pt pre.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt pre.2.2.2.2.2 ≤ W_c)
    (Be := Bpre) (Bbody := Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin)))))
    (KEOK.mono (drRecvPre_keok hepFit hep144_0 hWFit (Γ := tIn :: Γ)
        (.fst .v0) (.fst (.snd .v0)) (Bg := 0) (Bc := 0)
        (KEOK.struct _ rfl fun (.cons ⟨_, _⟩ _) h => h.2.1)
        (KEOK.struct _ rfl fun (.cons ⟨_, _, _⟩ _) h => h.2.2)) (by dsimp only [Bpre]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tSetE)
    (Qe := fun _ y => ∀ s, y = some s → DrMidWFK ℓ Pt (epMax + 1) s.1 ∧ s.2.2.length ≤ 2000)
    (Be := Bset) (Bbody := Bcons + (0 + ((0 + Bspqr) + (0 + Bfin))))
    (KEOK.mono (drRecvChainSetup_keok hℓ6 hcap hepFit1 hRoot hKpg (Γ := tPreE :: tIn :: Γ)
        (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1)) (Bp := 0) (Bth := 0) (Brc := 0)
        (KEOK.struct _ rfl fun (.cons pre _) h => (h.2 pre rfl).1)
        (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial))
      (by dsimp only [Bset]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (drRecvConsumeOutT ℓ))
    (Qa := fun _ y => ∀ (p : (liftTy (Pt := Pt) tConsE).denote),
      y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Bc := Bcons) (Bk := 0 + ((0 + Bspqr) + (0 + Bfin)))
    (KCOK.mono (drRecvConsume_kcok hℓ6 hcap hCs (Γ := tSetE :: tPreE :: tIn :: Γ)
        (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
        (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0) (Bth := 0) (Bctr := 0) (Brcs := 0) (Bact := 0)
        (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun (.cons s _) h => (h.2 s rfl).1.1)
        (KEOK.struct _ rfl fun (.cons s _) h => (h.2 s rfl).2)) (by dsimp only [Bcons]; omega)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tConsE)
    (Qe := fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Be := 0) (Bbody := (0 + Bspqr) + (0 + Bfin))
    (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (.opt tPqE))
    (Qa := fun _ y => Sat (aEnc ℓ Pt)
      (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
      ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Bc := 0 + Bspqr) (Bk := 0 + Bfin)
    (hSpqr hℓ6 hcap hPt 598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ)
      (spqrRecvQry_xq17 S ℓ w Pt MP hWin) W_c hWFit
      (tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ) _
      (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3)))))) 0
      (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons _ (.cons pre _)))) h => by
        have hpre := h.1.1.1.2 pre rfl
        dsimp only [gpPqSt, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact ⟨hpre.1.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2⟩)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tPqE)
    (Qe := fun _ y => Sat (aEnc ℓ Pt)
      (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
      ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Be := 0) (Bbody := Bfin)
    (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  exact KCOK.ret (KEOK.mono
    (drRecvFinish_keok hℓ6 hcap hep144 hDmk (hMac W_c) (hDec W_c)
      (Γ := tPqE :: .opt tPqE :: tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ)
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) .v2 .v0
      (Bc := 0) (Bp := 0) (Brem := 0) (Bctr := 0) (Bct := 0) (Bmid := 0) (Bcons := 0) (Bpq := 0)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩⟩⟩⟩
        dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]; exact h.1.1.1.1.1.1.2.2)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩⟩
        dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]; exact (h.1.1.1.1.1.2 pre rfl).1)
      (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩⟩
        dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]; exact (h.1.1.1.1.1.2 pre rfl).2.1)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩⟩
        dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]; exact (h.1.1.1.1.2 s rfl).1)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨co, _⟩⟩⟩
        dsimp only [Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get]; exact h.1.1.2 co rfl)
      (KEOK.struct _ rfl fun ρ7 h => by
        rcases ρ7 with _ | ⟨_, _⟩
        dsimp only [Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]; exact h.2.1))
    (by dsimp only [Bfin]; omega))

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK
