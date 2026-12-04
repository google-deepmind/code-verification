/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrReceiveKCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
-- proof-setup: allow-public-import (`SpqrQryOK`, `SpqrRecvQry`, `SpqrRecvKCOKStmt`, `spqrRecvBudget` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`DrSymQry`, `SymQryOK`, `drGlueSlope`, `drGlueConstK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv
-- proof-setup: allow-public-import (`compKindQueryCode17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`hwFour` in exported `compKindQueryCode17` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`X25519Pt` in exported `drReceive_hPt_x25519_witness`)
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp

/-!
# Outer `DrReceiveKCOK` Glue Around `spqrRecvComp` (`HaltedKindDrReceiveKCOK`, `#67`)

Untrusted, proofs only. Proves `HaltedKindDrRecvKCOK.DrReceiveKCOK` (`drReceiveKCOK_of` and the
closed `compKindQueryCode17` specialization `drReceiveKCOK_xq17` at `201 * W + 10264 * ℓ +
136,169,165,324`), plus `BqBraid17` (`54 * W + 3400 * ℓ + 10,602,166,033`),
`spqrQryOK_braidRecv_xq17`, and Regime A / Regime B witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps drRecvChainT ghostPartsT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpPqSt)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT
  drReceiveC drRecvConsumeOutT drRecvMsgT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt
  isDynAnsE2EOp isPow8E2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv (DrMidWFK DrSymQry
  SymQryOK drConsumePureK drFinishPureK drGhostJoinK drGhostSplitK drGlueConstK drGlueSlope
  drPrePureK drRcShpK drRecvChainSetup_keok drRecvConsume_kcok drRecvFinish_keok drRecvPre_keok
  drSetupPureK symAOp symAOp_tabled symKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drHooks drIe liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.conseq
  KCOK.ret KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK.caseOpt
  compKindQueryCode17 xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK
  SpqrRecvKCOKStmt SpqrRecvQry spqrAOp spqrAOp_tabled spqrKTag spqrRecvAddA spqrRecvBudget
  spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK spqrRecvPrepA spqrRecvResA spqrRecvSlope)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp (xq17_io_op_cap_le
  xqOpK_aes256CbcDec xqOpK_signalMsgVerifyMac xqOpK_spqrBraidRecv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp (xq17_chainStep_sharp_1024
  xq17_spqrChainAddEpoch_sharp_6p1M xq17_spqrChainFromVn_sharp_6p1M
  xq17_spqrChainNextKey_sharp_1024 xq17_spqrChainNextKey_sharp_6p1M
  xq17_spqrNegotiateInit_sharp_6p1M)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostSnapPartsShpW)

export Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv
  (SymQryOK DrSymQry)

/-! ## §1. Closed Budgets (`BqBraid17`, `drReceiveBudget17`) -/

/-- Closed `.spqrBraidRecv` query budget at `compKindQueryCode17` for query threshold `W + 2 ^ 21`. -/
@[expose] def BqBraid17 (ℓ W : ℕ) : ℕ :=
  54 * W + 3400 * ℓ + 10602166033

theorem BqBraid17_eq (ℓ W : ℕ) :
    BqBraid17 ℓ W = 54 * (W + 2 ^ 21) + 3400 * ℓ + 10488919825 := by
  unfold BqBraid17; omega

/-- Sixth conjunct of `SpqrRecvQry` at `compKindQueryCode17`. -/
theorem spqrQryOK_braidRecv_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrBraidRecv (W + 2 ^ 21) (BqBraid17 ℓ W) := by
  intro W x hx
  refine ⟨?_, trivial⟩
  have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (spqrAOp ℓ MP .spqrBraidRecv)
    (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl x
  rw [xqOpK_spqrBraidRecv] at h1
  have heq := BqBraid17_eq ℓ W
  dsimp only [spqrKTag] at hx ⊢
  have hm := Nat.mul_le_mul_left 54 hx
  omega

/-- Closed `.signalMsgVerifyMac` query budget at `compKindQueryCode17` for threshold `W + 4096`. -/
@[expose] def BqMac17 (ℓ W : ℕ) : ℕ :=
  54 * W + 3400 * ℓ + 12573457

/-- Closed `.aes256CbcDec` query budget at `compKindQueryCode17` for threshold `W + 1024`. -/
@[expose] def BqDec17 (ℓ W : ℕ) : ℕ :=
  54 * W + 3400 * ℓ + 2107578

/-- Parametric budget of `drReceiveC` from `Bspqr` and the six `DrSymQry` budgets. -/
@[expose] def drReceiveBudget (Bspqr : ℕ → ℕ)
    (BqRoot BqKpg BqCs BqDmk : ℕ) (BqMac BqDec : ℕ → ℕ) (ℓ W : ℕ) : ℕ :=
  Bspqr W +
    (2 * BqRoot + BqKpg + 25001 * BqCs + BqDmk + BqMac W + BqDec W) +
    drGlueSlope * W + 64 * ℓ + drGlueConstK

/-- Closed `compKindQueryCode17` budget of `drReceiveC` (`201/bit`, `10264 * ℓ + 136,169,165,324`). -/
@[expose] def drReceiveBudget17 (ℓ W : ℕ) : ℕ :=
  201 * W + 10264 * ℓ + 136169165324

theorem drReceiveBudget17_eq (ℓ W : ℕ) :
    drReceiveBudget17 ℓ W = 201 * W + 10264 * ℓ + 136169165324 := rfl

theorem drReceiveBudget_xq17_eq (ℓ W : ℕ) :
    drReceiveBudget
      (spqrRecvBudget 598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ))
      12000000 12000000 839296 12000000 (BqMac17 ℓ) (BqDec17 ℓ) ℓ W =
    drReceiveBudget17 ℓ W := by
  unfold drReceiveBudget drReceiveBudget17 spqrRecvBudget spqrRecvConstK
    spqrRecvJoinK spqrRecvGlueK spqrRecvResA spqrRecvAddA spqrRecvCrkA spqrRecvPrepA
    spqrRecvSlope BqBraid17 BqMac17 BqDec17
    drGlueSlope drGlueConstK drGhostSplitK drGhostJoinK
    drPrePureK drSetupPureK drConsumePureK drFinishPureK
  omega

/-! ## §2. `compKindQueryCode17` Dischargers for `SpqrRecvQry` and `DrSymQry` -/

/-- Static `compKindQueryCode17` bound (`≤ 12,000,000`) for small fixed-cap (`1024`, `rawExt = 2 ^ 17`)
ops at query length `≤ 2048`. -/
theorem xq17_small1024_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hcap : e2eOpGuardCap ℓ o = 1024)
    (hraw : e2eOpRawExt ℓ o 0 = 2 ^ 17)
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
  rw [hraw, h17] at h1
  omega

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

/-- Full 6-conjunct `DrSymQry` discharged at `compKindQueryCode17`. -/
theorem drSymQry_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    DrSymQry S ℓ w Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      12000000 12000000 839296 12000000 (BqMac17 ℓ) (BqDec17 ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .sessionRootCreateChain)
      (symAOp_tabled S ℓ Pt MP .sessionRootCreateChain) rfl rfl rfl rfl x hx, trivial⟩
  · intro x hx
    exact ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .sessionKeyPairGen)
      (symAOp_tabled S ℓ Pt MP .sessionKeyPairGen) rfl rfl rfl rfl x (hx.trans (by omega)), trivial⟩
  · intro x hx
    exact ⟨xq17_chainStep_sharp_1024 S ℓ w Pt MP hWin
      (symAOp_tabled S ℓ Pt MP .chainStep) x hx, trivial⟩
  · intro x hx
    exact ⟨xq17_small1024_static_op_le S ℓ w Pt MP hWin (symAOp ℓ MP .deriveMsgKeys)
      (symAOp_tabled S ℓ Pt MP .deriveMsgKeys) rfl rfl rfl rfl x (hx.trans (by omega)), trivial⟩
  · intro W x hx
    refine ⟨?_, trivial⟩
    have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (symAOp ℓ MP .signalMsgVerifyMac)
      (symAOp_tabled S ℓ Pt MP .signalMsgVerifyMac) rfl x
    rw [xqOpK_signalMsgVerifyMac] at h1
    dsimp only [symKTag] at hx ⊢
    have hm := Nat.mul_le_mul_left 54 hx
    unfold BqMac17; omega
  · intro W x hx
    refine ⟨?_, trivial⟩
    have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (symAOp ℓ MP .aes256CbcDec)
      (symAOp_tabled S ℓ Pt MP .aes256CbcDec) rfl x
    rw [xqOpK_aes256CbcDec] at h1
    dsimp only [symKTag] at hx ⊢
    have hm := Nat.mul_le_mul_left 54 hx
    unfold BqDec17; omega

/-! ## §6. Main `DrReceiveKCOK` Assembly & `compKindQueryCode17` Specialization -/

section Assembly

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **Parametric `DrReceiveKCOK`** from `SpqrRecvKCOKStmt` (`a86ca73ff8`), `SpqrRecvQry`, and
`DrSymQry`. -/
theorem drReceiveKCOK_of [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ)
    (hSpqrQry : SpqrRecvQry S ℓ w Pt MP hWin qc Q_dom BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin qc Q_dom)
    (BqRoot BqKpg BqCs BqDmk : ℕ) (BqMac BqDec : ℕ → ℕ)
    (hSymQry : DrSymQry S ℓ w Pt MP hWin qc Q_dom BqRoot BqKpg BqCs BqDmk BqMac BqDec) :
    DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom
      (drReceiveBudget (spqrRecvBudget BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid)
        BqRoot BqKpg BqCs BqDmk BqMac BqDec ℓ) := by
  obtain ⟨hRoot, hKpg, hCs, hDmk, hMac, hDec⟩ := hSymQry
  intro epMax W_c hepFit1 hep144 hWFit Γ P e Be he
  have hepFit : Fits w epMax := lt_of_le_of_lt (Nat.le_succ epMax) hepFit1
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  let Bspqr := spqrRecvBudget BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid W_c
  let Bpre := drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK
  let Bset := 2 * BqRoot + BqKpg + drSetupPureK
  let Bcons := 25001 * BqCs + drConsumePureK
  let Bfin := BqDmk + BqMac W_c + BqDec W_c + drGhostJoinK + drFinishPureK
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
  refine KCOK.conseq
    (KCOK.bind (Bc := Be) (Bk := Bpre + (Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin))))))
      (KCOK.ret he) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h)
    (by
      dsimp only [Bspqr, Bpre, Bset, Bcons, Bfin]
      unfold drReceiveBudget drGlueConstK; omega)
  -- (1) Pre
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) tPreE)
    (Qe := fun _ y => ∀ pre, y = some pre →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) pre.1 ∧
      bLen ℓ Pt pre.2.2.2.2.1 ≤ W_c ∧
      bLen ℓ Pt pre.2.2.2.2.2 ≤ W_c)
    (Be := Bpre) (Bbody := Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin)))))
    (KEOK.conseq
      (drRecvPre_keok hepFit hep144_0 hWFit (Γ := tIn :: Γ)
        (.fst .v0) (.fst (.snd .v0)) (Bg := 0) (Bc := 0)
        (KEOK.struct _ rfl fun ρ1 h => by rcases ρ1 with _ | ⟨⟨g0, _⟩, _⟩; exact h.2.1)
        (KEOK.struct _ rfl fun ρ1 h => by rcases ρ1 with _ | ⟨⟨_, c0, _⟩, _⟩; exact h.2.2))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Bpre]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by dsimp only [liftE2EExpr, Expr.eval] at h; cases h))
    ?_
  -- (2) ChainSetup
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) tSetE)
    (Qe := fun _ y => ∀ s, y = some s → DrMidWFK ℓ Pt (epMax + 1) s.1 ∧ s.2.2.length ≤ 2000)
    (Be := Bset) (Bbody := Bcons + (0 + ((0 + Bspqr) + (0 + Bfin))))
    (KEOK.conseq
      (drRecvChainSetup_keok hℓ hcap hepFit1 hRoot hKpg (Γ := tPreE :: tIn :: Γ)
        (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1))
        (Bp := 0) (Bth := 0) (Brc := 0)
        (KEOK.struct _ rfl fun ρ2 h => by rcases ρ2 with _ | ⟨pre, _⟩; exact (h.2 pre rfl).1)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Bset]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by dsimp only [liftE2EExpr, Expr.eval] at h; cases h))
    ?_
  -- (3) Consume
  refine KCOK.bind
    (a := liftTy (Pt := Pt) (drRecvConsumeOutT ℓ))
    (Qa := fun _ y =>
      ∀ (p : (liftTy (Pt := Pt) tConsE).denote),
        y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Bc := Bcons) (Bk := 0 + ((0 + Bspqr) + (0 + Bfin)))
    (KCOK.conseq
      (drRecvConsume_kcok hℓ hcap hCs (Γ := tSetE :: tPreE :: tIn :: Γ)
        (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
        (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0)
        (Bth := 0) (Bctr := 0) (Brcs := 0) (Bact := 0)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun ρ3 h => by rcases ρ3 with _ | ⟨s, _⟩; exact (h.2 s rfl).1.1)
        (KEOK.struct _ rfl fun ρ3 h => by rcases ρ3 with _ | ⟨s, _⟩; exact (h.2 s rfl).2))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Bcons]; omega))
    ?_
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) tConsE)
    (Qe := fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Be := 0) (Bbody := (0 + Bspqr) + (0 + Bfin))
    (KEOK.struct _ rfl fun ρ4 h => by rcases ρ4 with _ | ⟨y, _⟩; exact h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by dsimp only [liftE2EExpr, Expr.eval] at h; cases h))
    ?_
  -- (4) SpqrRecv (`hSpqr`)
  refine KCOK.bind
    (a := liftTy (Pt := Pt) (.opt tPqE))
    (Qa := fun _ y => Sat (aEnc ℓ Pt)
      (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
      ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Bc := 0 + Bspqr) (Bk := 0 + Bfin)
    (hSpqr hℓ hcap hPt BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid hSpqrQry W_c hWFit
      (tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ) _
      (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3)))))) 0
      (KEOK.struct _ rfl fun ρ5 h => by
        rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩
        have hpre := h.1.1.1.2 pre rfl
        dsimp only [gpPqSt, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact ⟨hpre.1.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2⟩))
    ?_
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) tPqE)
    (Qe := fun _ y => Sat (aEnc ℓ Pt)
      (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
      ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Be := 0) (Bbody := Bfin)
    (KEOK.struct _ rfl fun ρ6 h => by rcases ρ6 with _ | ⟨y, _⟩; exact h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by dsimp only [liftE2EExpr, Expr.eval] at h; cases h))
    ?_
  -- (5) Finish
  exact KCOK.ret
    (KEOK.conseq
      (drRecvFinish_keok hℓ hcap hep144 hDmk (hMac W_c) (hDec W_c)
        (Γ := tPqE :: .opt tPqE :: tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ)
        (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        .v2 .v0
        (Bc := 0) (Bp := 0) (Brem := 0) (Bctr := 0) (Bct := 0) (Bmid := 0) (Bcons := 0) (Bpq := 0)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, c0, _⟩, _⟩⟩⟩⟩⟩⟩⟩
          dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact h.1.1.1.1.1.1.2.2)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩⟩
          dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact (h.1.1.1.1.1.2 pre rfl).1)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩⟩
          dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact (h.1.1.1.1.1.2 pre rfl).2.1)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩⟩
          dsimp only [liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact (h.1.1.1.1.2 s rfl).1)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨co, _⟩⟩⟩
          dsimp only [Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact h.1.1.2 co rfl)
        (KEOK.struct _ rfl fun ρ7 h => by
          rcases ρ7 with _ | ⟨pq, _⟩
          dsimp only [Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]
          exact h.2.1))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Bfin]; omega))

end Assembly

/-- **Closed `compKindQueryCode17` `DrReceiveKCOK`** (`ℓ`-general for H7 and P4b, `ℓ ≤ 999999`),
conditional only on H-C's `SpqrRecvKCOKStmt` at `compKindQueryCode17`. -/
theorem drReceiveKCOK_xq17 (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)) :
    DrReceiveKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      (drReceiveBudget17 ℓ) := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  have h0 := drReceiveKCOK_of S ℓ w cap Pt MP hWin
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
    (fun _ _ => True) hℓ6 hcap hPt
    598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ)
    (spqrRecvQry_xq17 S ℓ w Pt MP hWin) hSpqr
    12000000 12000000 839296 12000000 (BqMac17 ℓ) (BqDec17 ℓ)
    (drSymQry_xq17 S ℓ w Pt MP hWin)
  intro epMax W_c hepFit1 hep144 hWFit Γ P e Be he
  refine KCOK.conseq (h0 epMax W_c hepFit1 hep144 hWFit Γ P e Be he)
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?_
  rw [drReceiveBudget_xq17_eq ℓ W_c]

/-! ## §7. Regime A (`w = 64`, `n = 2 ^ 20`, `ℓ ≤ 999999`) & Regime B (`w = 192`, `n = 2 ^ 130`, `ℓ = 999999`) Witnesses -/

section Witnesses

private theorem drHPt_of_hPtW {Pt : Type} [BitCodec Pt]
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
  obtain ⟨k, hk, h⟩ := hPtW
  intro p; rw [h p]; omega

/-- `hPt` witness at `X25519Pt`. -/
theorem drReceive_hPt_x25519_witness :
    ∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768 :=
  drHPt_of_hPtW Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.x25519Pt_fixed_width_le_512

end Witnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK
