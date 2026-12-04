/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import capChalS appears in RamAdv1CongrOK/RamAdv2CongrOK signatures
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import capChal appears in RamCoin2CongrOK signature
public import Computational.Proofs.WordRAM.Session.FsCodeDefs
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW/compileFsRAMRedsR appear in public bridge signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import WFits/sessionClassesAbs/sharedWF_fs/ImplWFit appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in exported per-reduction DSL WF signatures
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.AutoSessRestCongr
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# `WF` Foundations, Pure-DSL Loop Congruence, & RAM `FsCongrW` Bridge (`Session/FsCongrInst`)

**Not trusted.** Provides the structural `WF` constructors and generic 1-stage/2-stage pure-DSL and
word-RAM congruence infrastructure for `LinkSlices.FsSlice.congr_fs`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState ReceiveResult)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalHeader maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart Salt32
  lAeadR lChainPRG lHeader lIds lIdeal lPubOf lWire)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes FsPubAdv SlotAdv fsRatchetCostBudgetN idsOf
  ratchetFsAdapterBudgetN v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.Abstract (wireAnsBudget)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advCls
  advDflt advWire advWire2 coinCls coinDflt coinWire2 fsQ gameOf runAdv runAdv2 runCoin2
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv FsCostedReds LCt evalTwoStage1 fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec WireCodec capDec capImpl capQ evalRAMPhase
  runRAMHandleLoop runRAMStage1Loop stepFuel unifBridge)
open ReductionDsl (AtomicPureOp AtomicSymOp BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec
  Iface Mid OTCCATag Ops Sig TwoStageCostedReduction Ty UniformSamplerTag Var atomicFsOps atomicSig
  coinOnlyBaseIface fitBytesN fsaeadHeaderIface fsaeadPubCodec fsaeadPubTargetIface
  fsaeadRatchetCodec handlerImpl iterM runFuel saltPrfTargetIface slotOtccaCodec
  slotOtccaTargetIface wireOtccaTargetIface)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR_eval TEmbed liftC liftRed
  simulateQ_liftC_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin WireQueriesWithin compQFit compileRedB phaseOKG_coup
  phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard gsupp wireBridge
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampC)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (fsaeadHeaderCod_adm fsaeadPubCod_adm
  sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc
  sLay_opt_map_layEnc sLay_wireSaltCt_layEnc slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (length_lt_layEncList mem_layEnc_le_layEncList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsBack fsHdrOfQ fsHdrToQ)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code fsCovAdv fsLiftRest1 fsPadIface
  fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsPubAnsCap fsSlotAnsCap fsWF_pub fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false fsTblAdv_one_le_cost)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR compileFsRAMRedsR)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv padWireSurj
  pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LinkSlices (ImplWFitOn NatLeavesLt
  advEqW_of_allGameQueries fsAnsCap sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sharedWF_fs
  sharedWF_fs_dflt)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes FsCongrW ImplWFit PrgEq WFits
  advCoin advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit dsl_congrW)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)

namespace Computational.Proofs.WordRAM.Session.FsCongrInst

/-! ## 1. Fallback lemmas & structural `ValFitsW` / `WF` constructors -/

section WFFoundations

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `fsWF_slot` for every `t`. -/
theorem fsWF_slot_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) :
    fsWF_slot Pt ℓ w t (OracleRangeCodec.dflt (G := SlotG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_⟩
  rcases t with ⟨_, _⟩ | ⟨_, _⟩ <;>
    { dsimp only [slotOtccaWireBij, OracleRangeCodec.dflt, OracleRangeCodec.codec, fsSlotAnsCap]
      change 1 ≤ _; omega }

/-- `default` (`none`) on `SlotG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem fsWF_slot_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) :
    fsWF_slot Pt ℓ w t default := by
  have heq : (default : (SlotG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := SlotG Pt ℓ) t := by
    rcases t with _ | _ <;> rfl
  rw [heq]; exact fsWF_slot_dflt ℓ w t

/-- Fallback `OracleRangeCodec.dflt t` (`none`) satisfies `fsWF_pub` for every `t`. -/
theorem fsWF_pub_dflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) :
    fsWF_pub Pt ℓ w q t (OracleRangeCodec.dflt (G := FsPubG Pt ℓ) t) := by
  refine ⟨fun g x h => by subst h; cases g <;> exact trivial, ?_,
    fun g x h => by subst h; cases g <;> exact trivial⟩
  rcases t with (((((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
    { dsimp only [fsaeadPubWireBij, OracleRangeCodec.dflt, OracleRangeCodec.codec, fsPubAnsCap]
      change 1 ≤ _; omega }

/-- `default` (`none`) on `FsPubG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem fsWF_pub_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) :
    fsWF_pub Pt ℓ w q t default := by
  have heq : (default : (FsPubG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := FsPubG Pt ℓ) t := by
    rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl
  rw [heq]; exact fsWF_pub_dflt ℓ w q t

/-- `default` (`none`) on `FsG Pt ℓ` coincides with `OracleRangeCodec.dflt t`. -/
theorem sharedWF_fs_default {Pt : Type} [BitCodec Pt] [SampleableType Pt] (ℓ w n q : ℕ)
    (t : (FsG Pt ℓ).Domain) :
    sharedWF_fs Pt ℓ w n q t default := by
  have heq : (default : (FsG Pt ℓ).Range t) = OracleRangeCodec.dflt (G := FsG Pt ℓ) t := by
    rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl
  rw [heq]; exact sharedWF_fs_dflt ℓ w n q t

/-- Monotonicity of `NatLeavesLt` in the bound `B`. -/
theorem natLeavesLt_mono {S : Sig} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ (t : Ty S) (v : t.denote), NatLeavesLt B₁ t v → NatLeavesLt B₂ t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hv => Nat.lt_of_lt_of_le hv hB
  | .opt _, none, _ => trivial
  | .opt t, some a, hv => natLeavesLt_mono hB t a hv
  | .prod t u, v, hv => ⟨natLeavesLt_mono hB t v.1 hv.1, natLeavesLt_mono hB u v.2 hv.2⟩
  | .sum t _, .inl a, hv => natLeavesLt_mono hB t a hv
  | .sum _ u, .inr b, hv => natLeavesLt_mono hB u b hv
  | .list t, _, hv => fun a ha => natLeavesLt_mono hB t a (hv a ha)
  | .tbl t, _, hv => fun k => natLeavesLt_mono hB t _ (hv k)

/-- Structural `ValFitsW` criterion on table-free `atomicSig ℓ Pt` types. -/
theorem valFitsW_of_sLay_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      NatLeavesLt (2 ^ w) t v →
      Fits w (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v).length →
      ValFitsW w (aEnc ℓ Pt) t v
  | .base _, _, _, _, hf => by simpa only [sLay, layEnc, ValFitsW] using hf
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, hNat, _ => hNat
  | .opt _, _, none, _, _ => trivial
  | .opt t, h, some a, hNat, hf =>
      valFitsW_of_sLay_fits t h a hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .prod t u, h, v, hNat, hf =>
      ⟨valFitsW_of_sLay_fits t h.1 v.1 hNat.1 (fits_mono hf (by simp [sLay, layEnc])),
       valFitsW_of_sLay_fits u h.2 v.2 hNat.2 (fits_mono hf (by simp [sLay, layEnc]))⟩
  | .sum t _, h, .inl a, hNat, hf =>
      valFitsW_of_sLay_fits t h.1 a hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .sum _ u, h, .inr b, hNat, hf =>
      valFitsW_of_sLay_fits u h.2 b hNat (fits_mono hf (by simp [sLay, layEnc]))
  | .list t, h, l, hNat, hf =>
      ⟨fits_mono hf (Nat.le_of_lt
         (by simpa only [sLay, layEnc] using length_lt_layEncList (enc := aEnc ℓ Pt) (sLay ℓ Pt t h) l)),
       fun x hx => valFitsW_of_sLay_fits t h x (hNat x hx)
         (fits_mono hf
           (by simpa only [sLay, layEnc] using mem_layEnc_le_layEncList (enc := aEnc ℓ Pt) (sLay ℓ Pt t h) l x hx))⟩
  | .tbl _, h, _, _, _ => nomatch h

private theorem slotOtccaCod_natLeavesLt {ℓ B : ℕ} {Pt : Type} (g : OTCCATag)
    (v : ((slotOtccaTargetIface ℓ Pt).cod g).denote) :
    NatLeavesLt B ((slotOtccaTargetIface ℓ Pt).cod g) v := by
  cases g
  · rcases v with _ | ⟨⟨_, _⟩, _⟩ <;> trivial
  · rcases v with _ | _ <;> trivial

private theorem slotOtcca_ansBack_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (g : OTCCATag) (h : ((slotOtccaTargetIface ℓ Pt).cod g).NoTbl)
    (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote)
    (y : (SlotG Pt ℓ).Range ((slotOtccaWireBij ℓ Pt).toQ g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g) h)
      ((slotOtccaWireBij ℓ Pt).ansBack g x y) =
    ((OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g x)).encode y) := by
  cases g
  · dsimp only [slotOtccaTargetIface, slotOtccaWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.wireSaltCtT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.wireSaltCtT) h ReductionDsl.wireSaltCtOfV
      (sLay_wireSaltCt_layEnc h)]
    rcases y with _ | ⟨⟨_, _⟩, _⟩
    · rfl
    · simp only [Option.map_some, ReductionDsl.wireSaltCtOfV, ReductionDsl.wireSaltCtV,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.salt32OfV_salt32V]; rfl
  · dsimp only [slotOtccaTargetIface, slotOtccaWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).opt.NoTbl at h
    rw [sLay_layEnc]; rcases y with _ | m <;> rfl

private theorem sLay_fsSendRecvSt_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (h : (Ty.prod (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.fsRecvStT).NoTbl)
    (p : (Ty.prod (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.fsRecvStT).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) h) p =
      BitCodec.encode (ReductionDsl.fsSendStOfV p.1, ReductionDsl.fsRecvStOfV p.2) := by
  rcases p with ⟨ss, rs⟩
  rw [sLay_layEnc]
  change ((ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).bitCodec h.1).encode ss ++
      ((ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).bitCodec h.2).encode rs =
    BitCodec.encode (ReductionDsl.fsSendStOfV ss, ReductionDsl.fsRecvStOfV rs)
  rw [← sLay_layEnc _ h.1, ← sLay_layEnc _ h.2, sLay_fsSendSt_layEnc, sLay_fsRecvSt_layEnc]; rfl

private theorem fsaeadPub_ansBack_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (g : FSAEADTag) (h : ((fsaeadPubTargetIface ℓ Pt).cod g).NoTbl)
    (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote)
    (y : (FsPubG Pt ℓ).Range ((fsaeadPubWireBij ℓ Pt).toQ g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g) h)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x y) =
    ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) ((fsaeadPubWireBij ℓ Pt).toQ g x)).encode y) := by
  cases g with
  | tr | ch =>
    dsimp only [fsaeadPubTargetIface, fsaeadPubWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.lctT) h ReductionDsl.lctOfV (sLay_lct_layEnc h)]
    rcases y with _ | ⟨_, ⟨_, _⟩, _⟩
    · rfl
    · simp only [Option.map_some, ReductionDsl.lctOfV, ReductionDsl.lctV,
        ReductionDsl.wireSaltCtOfV, ReductionDsl.wireSaltCtV,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.salt32OfV_salt32V]; rfl
  | cs =>
    dsimp only [fsaeadPubTargetIface, fsaeadPubWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsSendStT) h ReductionDsl.fsSendStOfV
      (sLay_fsSendSt_layEnc h)]
    rcases y with _ | ⟨_, _⟩ <;> rfl
  | cr =>
    dsimp only [fsaeadPubTargetIface, fsaeadPubWireBij, OracleRangeCodec.codec] at h y ⊢
    change (Ty.prod (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.fsRecvStT).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := .prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) h
      (fun p => (ReductionDsl.fsSendStOfV p.1, ReductionDsl.fsRecvStOfV p.2))
      (sLay_fsSendRecvSt_layEnc h)]
    rcases y with _ | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ <;> rfl
  | dl | ij =>
    dsimp only [fsaeadPubTargetIface, fsaeadPubWireBij, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsRrT (ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt))).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsRrT ReductionDsl.PlainT) h
      (ReductionDsl.fsRrDec id)
      (sLay_fsRr_layEnc (msgT := ReductionDsl.PlainT) h id (sLay_layEnc ReductionDsl.PlainT _))]
    rcases y with _ | (_ | ⟨_, _ | _⟩) <;> rfl

private theorem fsHdr_ansBack_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g : FSAEADTag) (h : ((fsaeadHeaderIface ℓ Pt).cod g).NoTbl)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote)
    (y : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g x)) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g) h)
      (fsHdrAnsBack ℓ Pt g x y) =
    ((OracleRangeCodec.codec (G := FsG Pt ℓ) (fsHdrToQ ℓ Pt g x)).encode y) := by
  cases g with
  | tr | ch =>
    dsimp only [fsaeadHeaderIface, fsHdrToQ, fsHdrAnsBack, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.lctT) h ReductionDsl.lctOfV (sLay_lct_layEnc h)]
    rcases y with _ | ⟨_, ⟨_, _⟩, _⟩
    · rfl
    · simp only [Option.map_some, ReductionDsl.lctOfV, ReductionDsl.lctV,
        ReductionDsl.wireSaltCtOfV, ReductionDsl.wireSaltCtV,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.salt32OfV_salt32V]; rfl
  | cs =>
    dsimp only [fsaeadHeaderIface, fsHdrToQ, fsHdrAnsBack, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsSendStT) h ReductionDsl.fsSendStOfV
      (sLay_fsSendSt_layEnc h)]
    rcases y with _ | ⟨_, _⟩ <;> rfl
  | cr =>
    dsimp only [fsaeadHeaderIface, fsHdrToQ, fsHdrAnsBack, OracleRangeCodec.codec] at h y ⊢
    change (Ty.prod (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.fsRecvStT).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := .prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) h
      (fun p => (ReductionDsl.fsSendStOfV p.1, ReductionDsl.fsRecvStOfV p.2))
      (sLay_fsSendRecvSt_layEnc h)]
    rcases y with _ | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ <;> rfl
  | dl | ij =>
    dsimp only [fsaeadHeaderIface, fsHdrToQ, fsHdrAnsBack, OracleRangeCodec.codec] at h y ⊢
    change (ReductionDsl.fsRrT
      (Ty.prod (ReductionDsl.lpubT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.PlainT)).NoTbl at h
    rw [sLay_opt_map_layEnc (msgT := ReductionDsl.fsRrT (.prod ReductionDsl.lpubT ReductionDsl.PlainT))
      h (ReductionDsl.fsRrDec fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
      (sLay_fsRr_layEnc (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT) h
        (fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
        (fun ⟨pv, m⟩ => by
          change layEnc (aEnc ℓ Pt)
              ((sLay ℓ Pt ReductionDsl.lpubT h.2.2.1).prod
                (sLay ℓ Pt ReductionDsl.PlainT h.2.2.2)) (pv, m) =
            BitCodec.encode (ReductionDsl.lpubOfV pv) ++ BitCodec.encode m
          rw [layEnc_prod, sLay_lpub_layEnc h.2.2.1 pv, sLay_layEnc ReductionDsl.PlainT _ m]))]
    rcases y with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩)
    · rfl
    · rfl
    · rfl
    · simp only [Option.map_some, ReductionDsl.fsRrDec, ReductionDsl.fsRrEnc,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]; rfl

/-- `fsSlotAnsCap ℓ tag < 2 ^ w` under `64 ≤ w` and `ℓ < 10 ^ 6`. -/
theorem fsSlotAnsCap_lt_two_pow_w {ℓ w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (tag : OTCCATag) : fsSlotAnsCap ℓ tag < 2 ^ w := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  cases tag <;> { dsimp only [fsSlotAnsCap]; omega }

/-- `fsPubAnsCap ℓ q tag < 2 ^ w` under `64 ≤ w`, `ℓ < 10 ^ 6`, and `2 * (q + 1) + 25002 < 2 ^ 32`. -/
theorem fsPubAnsCap_lt_two_pow_w {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (tag : FSAEADTag) :
    fsPubAnsCap ℓ q tag < 2 ^ w := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hfsQ : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  cases tag <;> { dsimp only [fsPubAnsCap]; omega }

/-- `fsAnsCap ℓ q n tag < 2 ^ w`. -/
theorem fsAnsCap_lt_two_pow_w {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (tag : FSAEADTag) :
    fsAnsCap ℓ q n tag < 2 ^ w := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hfsQ : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hSlot' : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := hWin.1; omega)) hSlot
  cases tag <;> { dsimp only [fsAnsCap, sessQueryMaxSlot] at hSlot' ⊢; omega }

/-- Establish `fsWF_slot Pt ℓ w t y` directly from its encoded bit-length bound. -/
theorem fsWF_slot_of_len {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (t : (SlotG Pt ℓ).Domain) (y : (SlotG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) t).encode y).length ≤
      fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ t).1) :
    fsWF_slot Pt ℓ w t y := by
  refine ⟨fun g x h => ?_, hlen⟩; subst h
  have hcap := fsSlotAnsCap_lt_two_pow_w hw64 hℓ
    ((slotOtccaWireBij ℓ Pt).ofQ ((slotOtccaWireBij ℓ Pt).toQ g x)).1
  refine valFitsW_of_sLay_fits _
    (Computational.Proofs.WordRAM.Native.SessAnsBridge.adm_noTbl _
      (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g)) _ (slotOtccaCod_natLeavesLt g _) ?_
  rw [slotOtcca_ansBack_layEnc]; exact Nat.lt_of_le_of_lt hlen hcap

/-- Establish `fsWF_pub Pt ℓ w q t y` from its encoded bit-length bound and `NatLeavesLt (2 ^ 58)`. -/
theorem fsWF_pub_of_len_nat {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (t : (FsPubG Pt ℓ).Domain) (y : (FsPubG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) t).encode y).length ≤
      fsPubAnsCap ℓ q ((fsaeadPubWireBij ℓ Pt).ofQ t).1)
    (hnat : ∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
      NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod g)
        ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y))) :
    fsWF_pub Pt ℓ w q t y := by
  refine ⟨fun g x h => ?_, hlen, hnat⟩
  have hnat' := hnat g x h; subst h
  have h58w : 2 ^ 58 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hcap := fsPubAnsCap_lt_two_pow_w hw64 hℓ hq32
    ((fsaeadPubWireBij ℓ Pt).ofQ ((fsaeadPubWireBij ℓ Pt).toQ g x)).1
  refine valFitsW_of_sLay_fits _
    (Computational.Proofs.WordRAM.Native.SessAnsBridge.adm_noTbl _
      (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g)) _ (natLeavesLt_mono h58w _ _ hnat') ?_
  rw [fsaeadPub_ansBack_layEnc]; exact Nat.lt_of_le_of_lt hlen hcap

/-- Establish `sharedWF_fs Pt ℓ w n q t y` from its encoded bit-length bound and `NatLeavesLt (2 ^ 58)`. -/
theorem sharedWF_fs_of_len_nat {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode y).length ≤
      fsAnsCap ℓ q n (fsHdrOfQ ℓ Pt t).1)
    (hnat : ∀ g x (h : t = fsHdrToQ ℓ Pt g x),
      NatLeavesLt (2 ^ 58) ((fsaeadHeaderIface ℓ Pt).cod g)
        (fsHdrAnsBack ℓ Pt g x (h ▸ y))) :
    sharedWF_fs Pt ℓ w n q t y := by
  refine ⟨fun g x h => ?_, hlen, hnat⟩
  have hnat' := hnat g x h; subst h
  have h58w : 2 ^ 58 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)
  have hcap := fsAnsCap_lt_two_pow_w hWin hℓ hq32 hW (fsHdrOfQ ℓ Pt (fsHdrToQ ℓ Pt g x)).1
  refine valFitsW_of_sLay_fits _
    (Computational.Proofs.WordRAM.Native.SessAnsBridge.adm_noTbl _
      (fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) g)) _ (natLeavesLt_mono h58w _ _ hnat') ?_
  rw [fsHdr_ansBack_layEnc]; exact Nat.lt_of_le_of_lt hlen hcap

end WFFoundations

/-! ## 2. Generic Abstract Two-Stage Machine (`S2Mach`) & Pure-DSL Loop Congruence -/

section GenericS2Mach

private theorem uniformFin_bind_const {β : Type} (u : Nat) (y : β) :
    (($[0..u] : ProbComp (Fin (u + 1))) >>= fun _ => (pure y : ProbComp β)) =ᵈ
      (pure y : ProbComp β) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_const _ _)

private theorem evalDistEq_bind_of_support {α β : Type} (oa : ProbComp α)
    {f g : α → ProbComp β} (h : ∀ a ∈ support oa, f a =ᵈ g a) :
    (oa >>= f) =ᵈ (oa >>= g) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support oa f g fun a ha => (h a ha).evalDist_eq)

/-- Unified state for all 2-stage DSL (`Adv`/`Coin`) and Word-RAM (`Adv`/`Coin`) loop congruences. -/
private inductive S2State (Out σR σ : Type) : Type
  | halted (out : Out) (s : σ)
  | stage1 (fuel : ℕ) (sR : σR) (s : σ)
  | stage2 (fuel : ℕ) (sR : σR) (s : σ)

/-- Abstract 2-stage state machine parameterized over coin, stage-1/2 transitions, and post-actions. -/
private structure S2Mach {κ : Type} (G : OracleSpec κ) (aOut Out σR σ : Type) where
  dflt : aOut
  qR : ℕ
  coin : ∀ u, σ → ProbComp (Fin (u + 1) × σ)
  done1 : aOut → σR → σ → ProbComp (Out × σ)
  fin : aOut → σR → σ → ProbComp (Out × σ)
  stepPre : ∀ t : G.Domain, σR → σ → ProbComp ((G.Range t × σR ⊕ G.Range t × σR) × σ)
  stepPost : ∀ t : G.Domain, σR → σ → ProbComp ((G.Range t × σR) × σ)

private def S2Mach.finishPost {κ : Type} {G : OracleSpec κ} {aOut Out σR σ : Type}
    (M : S2Mach G aOut Out σR σ) : aOut × S2State Out σR σ → ProbComp (Out × σ)
  | (_, .halted o s) => pure (o, s)
  | (b, .stage1 _ sR s) => M.done1 b sR s
  | (b, .stage2 _ sR s) => M.fin b sR s

private def S2Mach.loopImpl {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {aOut Out σR σ : Type} (M : S2Mach G aOut Out σR σ) :
    QueryImpl (unifSpec + G) (StateT (S2State Out σR σ) ProbComp)
  | .inl u => fun
      | .halted o s => (fun v => (v, .halted o s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .stage1 fuel sR s => (fun p => (p.1, .stage1 fuel sR p.2)) <$> M.coin u s
      | .stage2 fuel sR s => (fun p => (p.1, .stage2 fuel sR p.2)) <$> M.coin u s
  | .inr t => fun
      | .halted o s => pure (default, .halted o s)
      | .stage1 0 sR s => (fun p => (default, .halted p.1 p.2)) <$> M.done1 M.dflt sR s
      | .stage1 (fuel' + 1) sR s =>
          (fun p => match p.1 with
            | .inl (r, sR') => (r, .stage1 fuel' sR' p.2)
            | .inr (r, sR₂) => (r, .stage2 M.qR sR₂ p.2)) <$> M.stepPre t sR s
      | .stage2 0 sR s => (fun p => (default, .halted p.1 p.2)) <$> M.fin M.dflt sR s
      | .stage2 (fuel' + 1) sR s =>
          (fun p => (p.1.1, .stage2 fuel' p.1.2 p.2)) <$> M.stepPost t sR s

private theorem S2Mach.coinUnif_loopImpl {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {aOut Out σR σ : Type} (M : S2Mach G aOut Out σR σ)
    (hc : ∀ u s, M.coin u s =ᵈ ((fun v => (v, s)) <$> ($[0..u] : ProbComp (Fin (u + 1))))) :
    CoinUnif (advCoin G) M.loopImpl := by
  intro n st
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨o, s⟩ | ⟨fuel, sR, s⟩ | ⟨fuel, sR, s⟩
  · exact EvalDistEq.rfl
  · change ((fun p => (p.1, S2State.stage1 fuel sR p.2)) <$> M.coin n s) =ᵈ
      ((fun u => (u, S2State.stage1 fuel sR s)) <$> $[0..n])
    simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, S2State.stage1 fuel sR p.2))
  · change ((fun p => (p.1, S2State.stage2 fuel sR p.2)) <$> M.coin n s) =ᵈ
      ((fun u => (u, S2State.stage2 fuel sR s)) <$> $[0..n])
    simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, S2State.stage2 fuel sR p.2))

private theorem S2Mach.loopImpl_halted {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {aOut Out σR σ : Type} (M : S2Mach G aOut Out σR σ)
    (oa : OracleComp (unifSpec + G) aOut) (o : Out) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.halted o s) >>= M.finishPost) =ᵈ
      (pure (o, s) : ProbComp (Out × σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    change ((pure (b, S2State.halted o s) : ProbComp _) >>= M.finishPost) =ᵈ _
    simp [S2Mach.finishPost]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
    rcases q with u | t
    · change (((fun v => (v, S2State.halted o s)) <$> $[0..u]) >>= fun p =>
          (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
      rw [bind_map_left]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u _)
    · change ((pure (default, S2State.halted o s) : ProbComp _) >>= fun p =>
          (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
      rw [pure_bind]; exact ih default

private theorem S2Mach.loopImpl_stage2 {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {aOut Out σR σ : Type} (M : S2Mach G aOut Out σR σ)
    (run2 : OracleComp (unifSpec + G) aOut → ℕ → σR → σ → ProbComp (Out × σ))
    (hPure : ∀ b fuel sR s, run2 (pure b) fuel sR s = M.fin b sR s)
    (hCoin : ∀ u k fuel sR s,
      run2 (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel sR s =
        (M.coin u s >>= fun p => run2 (k p.1) fuel sR p.2))
    (hZero : ∀ t k sR s,
      run2 (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 sR s = M.fin M.dflt sR s)
    (hSucc : ∀ t k fuel' sR s,
      run2 (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) sR s =
        (M.stepPost t sR s >>= fun p => run2 (k p.1.1) fuel' p.1.2 p.2))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : ℕ) (sR : σR) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ
      run2 oa fuel sR s := by
  induction oa using OracleComp.inductionOn generalizing fuel sR s with
  | pure b =>
    change ((pure (b, S2State.stage2 fuel sR s) : ProbComp _) >>= M.finishPost) =ᵈ _
    rw [pure_bind, hPure]; rfl
  | query_bind q k ih =>
    rcases q with u | t
    · rw [hCoin]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
      change (((fun p => (p.1, S2State.stage2 fuel sR p.2)) <$> M.coin u s) >>= fun p =>
          (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
      rw [bind_map_left]; exact EvalDistEq.rfl.bind fun p => ih p.1 fuel sR p.2
    · cases fuel with
      | zero =>
        rw [hZero]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        change (((fun p => (default, S2State.halted p.1 p.2)) <$> M.fin M.dflt sR s) >>= fun p =>
            (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
        rw [bind_map_left]
        refine (EvalDistEq.rfl.bind fun (p : Out × σ) => M.loopImpl_halted (k default) p.1 p.2).trans ?_
        simp
      | succ fuel' =>
        rw [hSucc]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        change (((fun p => (p.1.1, S2State.stage2 fuel' p.1.2 p.2)) <$> M.stepPost t sR s) >>= fun p =>
            (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
        rw [bind_map_left]; exact EvalDistEq.rfl.bind fun p => ih p.1.1 fuel' p.1.2 p.2

private theorem S2Mach.loopImpl_stage1 {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {aOut Out σR σ : Type} (M : S2Mach G aOut Out σR σ)
    (run1 run2 : OracleComp (unifSpec + G) aOut → ℕ → σR → σ → ProbComp (Out × σ))
    (hStage2 : ∀ oa fuel sR s,
      ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ run2 oa fuel sR s)
    (hPure : ∀ b fuel sR s, run1 (pure b) fuel sR s = M.done1 b sR s)
    (hCoin : ∀ u k fuel sR s,
      run1 (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel sR s =
        (M.coin u s >>= fun p => run1 (k p.1) fuel sR p.2))
    (hZero : ∀ t k sR s,
      run1 (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 sR s = M.done1 M.dflt sR s)
    (hSucc : ∀ t k fuel' sR s,
      run1 (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) sR s =
        (M.stepPre t sR s >>= fun p => match p.1 with
          | .inl (r, sR') => run1 (k r) fuel' sR' p.2
          | .inr (r, sR₂) => run2 (k r) M.qR sR₂ p.2))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : ℕ) (sR : σR) (s : σ) :
    ((simulateQ M.loopImpl oa).run (.stage1 fuel sR s) >>= M.finishPost) =ᵈ
      run1 oa fuel sR s := by
  induction oa using OracleComp.inductionOn generalizing fuel sR s with
  | pure b =>
    change ((pure (b, S2State.stage1 fuel sR s) : ProbComp _) >>= M.finishPost) =ᵈ _
    rw [pure_bind, hPure]; rfl
  | query_bind q k ih =>
    rcases q with u | t
    · rw [hCoin]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
      change (((fun p => (p.1, S2State.stage1 fuel sR p.2)) <$> M.coin u s) >>= fun p =>
          (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
      rw [bind_map_left]; exact EvalDistEq.rfl.bind fun p => ih p.1 fuel sR p.2
    · cases fuel with
      | zero =>
        rw [hZero]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        change (((fun p => (default, S2State.halted p.1 p.2)) <$> M.done1 M.dflt sR s) >>= fun p =>
            (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
        rw [bind_map_left]
        refine (EvalDistEq.rfl.bind fun (p : Out × σ) => M.loopImpl_halted (k default) p.1 p.2).trans ?_
        simp
      | succ fuel' =>
        rw [hSucc]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]
        change (((fun p => match p.1 with
            | .inl (r, sR') => (r, S2State.stage1 fuel' sR' p.2)
            | .inr (r, sR₂) => (r, S2State.stage2 M.qR sR₂ p.2)) <$> M.stepPre t sR s) >>= fun p =>
            (simulateQ M.loopImpl (k p.1)).run p.2 >>= M.finishPost) =ᵈ _
        rw [bind_map_left]
        refine EvalDistEq.rfl.bind fun ⟨res, s'⟩ => ?_
        rcases res with ⟨r, sR'⟩ | ⟨r, sR₂⟩
        · exact ih r fuel' sR' s'
        · exact hStage2 (k r) M.qR sR₂ s'

private theorem S2Mach.congr {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {Out σR σ : Type} (M : S2Mach G Bool Out σR σ)
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    (LInv1 LInv2 : ℕ → σR → σ → Prop)
    (hc : ∀ u s, M.coin u s =ᵈ ((fun v => (v, s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))))
    (hCoin1 : ∀ fuel sR s u p, LInv1 fuel sR s → p ∈ support (M.coin u s) → LInv1 fuel sR p.2)
    (hCoin2 : ∀ fuel sR s u p, LInv2 fuel sR s → p ∈ support (M.coin u s) → LInv2 fuel sR p.2)
    (hPre : ∀ fuel', fuel' < M.qR → ∀ t, Q_in t → ∀ sR s, LInv1 (fuel' + 1) sR s →
      ∀ p ∈ support (M.stepPre t sR s),
        match p.1 with
        | .inl (r, sR') => WF_in t r ∧ LInv1 fuel' sR' p.2
        | .inr (r, sR₂) => WF_in t r ∧ LInv2 M.qR sR₂ p.2)
    (hPost : ∀ fuel', fuel' < M.qR → ∀ t, Q_in t → ∀ sR s, LInv2 (fuel' + 1) sR s →
      ∀ p ∈ support (M.stepPost t sR s), WF_in t p.1.1 ∧ LInv2 fuel' p.1.2 p.2)
    (hdflt : ∀ t, WF_in t default)
    {sR₀ : σR} {s₀ : σ} (hInit : LInv1 M.qR sR₀ s₀)
    {run1 : OracleComp (unifSpec + G) Bool → ℕ → σR → σ → ProbComp (Out × σ)}
    (hRun1 : ∀ Z, ((simulateQ M.loopImpl Z).run (.stage1 M.qR sR₀ s₀) >>= M.finishPost) =ᵈ
      run1 Z M.qR sR₀ s₀)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    run1 X M.qR sR₀ s₀ =ᵈ run1 X' M.qR sR₀ s₀ := by
  let SInv : S2State Out σR σ → Prop
    | .halted _ _ => True
    | .stage1 0 _ _ => True
    | .stage1 (fuel' + 1) sR s => fuel' < M.qR ∧ LInv1 (fuel' + 1) sR s
    | .stage2 0 _ _ => True
    | .stage2 (fuel' + 1) sR s => fuel' < M.qR ∧ LInv2 (fuel' + 1) sR s
  have hLoopFit : ImplWFitOn Q_in WF_in M.loopImpl SInv := by
    refine ⟨fun u st hst q hq => ?_, fun t ht st hst q hq => ?_⟩
    · rcases st with ⟨_, _⟩ | ⟨_ | fuel', sR, s⟩ | ⟨_ | fuel', sR, s⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact trivial
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact trivial
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨hst.1, hCoin1 (fuel' + 1) sR s u p hst.2 hp⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact trivial
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨hst.1, hCoin2 (fuel' + 1) sR s u p hst.2 hp⟩
    · rcases st with ⟨o, s⟩ | ⟨_ | fuel', sR, s⟩ | ⟨_ | fuel', sR, s⟩
      · change q ∈ support (pure (default, S2State.halted o s)) at hq
        rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        have hp' := hPre fuel' hst.1 t ht sR s hst.2 p hp
        rcases p with ⟨⟨r, sR'⟩ | ⟨r, sR₂⟩, s'⟩
        · cases fuel' with
          | zero => exact ⟨hp'.1, trivial⟩
          | succ f'' => exact ⟨hp'.1, Nat.lt_trans (Nat.lt_succ_self f'') hst.1, hp'.2⟩
        · rcases Nat.eq_zero_or_pos M.qR with hq | hq
          · exact ⟨hp'.1, by simp [SInv, hq]⟩
          · obtain ⟨qR', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
            refine ⟨hp'.1, ?_⟩
            have h2 := hp'.2; simp only [SInv, hq'] at h2 ⊢
            exact ⟨Nat.lt_succ_self qR', h2⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact ⟨hdflt t, trivial⟩
      · dsimp only [S2Mach.loopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        obtain ⟨hwf, hinv2⟩ := hPost fuel' hst.1 t ht sR s hst.2 p hp
        cases fuel' with
        | zero => exact ⟨hwf, trivial⟩
        | succ f'' => exact ⟨hwf, Nat.lt_trans (Nat.lt_succ_self f'') hst.1, hinv2⟩
  have hInitSt : SInv (.stage1 M.qR sR₀ s₀) := by
    rcases Nat.eq_zero_or_pos M.qR with hq | hq
    · simp [SInv, hq]
    · obtain ⟨qR', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
      simp only [SInv, hq'] at hInit ⊢
      exact ⟨Nat.lt_succ_self qR', hInit⟩
  have hDist := advEqW_of_allGameQueries (fun _ => default) hdflt hGX' hXX'
    M.loopImpl SInv (M.coinUnif_loopImpl hc) hLoopFit (.stage1 M.qR sR₀ s₀) hInitSt
  exact (hRun1 X).symm.trans ((EvalDistEq.bind hDist fun z => EvalDistEq.refl (M.finishPost z)).trans (hRun1 X'))

end GenericS2Mach

section DslLoopCongr

/-- **1-stage pure-DSL `AdvEqW` congruence** from `DslRedWFit`. -/
theorem costedRed_advEqW_of_stepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_out : ∀ t : W.Domain, W.Range t → Prop}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {R_d : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hFitR : DslRedWFit WF_out WF_in Q_in qF R_d)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hqX' : IsQueryBoundP X' (fun q => q.isRight = true) qF)
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    AdvEqW WF_out (R_d.eval (fun _ => X) ()) (R_d.eval (fun _ => X') ()) :=
  dsl_congrW hIU hFitR hqX' hGX' hXX'

private def dslS2PostRun {S : Sig} {O : Ops S} {ιT κ : Type} {T : OracleSpec ιT}
    {G : OracleSpec κ} {I : Iface S T} {Cd : GameCodec S G} {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out)
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ)
    (sR : R.σ.denote) : OracleComp T out.denote := do
  let (b, sR₂) ← runFuel R.handlePost dflt oa fuel sR
  R.finish.eval (.cons sR₂ (.cons b (.cons () .nil)))

private def dslS2Stage12Run {S : Sig} {O : Ops S} {ιT κ : Type} {T : OracleSpec ιT}
    {G : OracleSpec κ} {I : Iface S T} {Cd : GameCodec S G} {rIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out)
    (dflt : aOut.denote) (qR : ℕ) (oa : OracleComp (unifSpec + G) aOut.denote)
    (fuel : ℕ) (sR : R.σ.denote) : OracleComp T out.denote := do
  let m ← R.run1 dflt oa fuel sR
  let _ ← match m with
    | .done b s' => R.chDone.eval (.cons s' (.cons b .nil))
    | .paused _ c _ _ _ => pure c
  R.eval2 m () qR dflt

private theorem evalTwoStage1_eq_init_bind_stage12 {S : Sig} {O : Ops S} {ιT κ : Type}
    {T : OracleSpec ιT} {G : OracleSpec κ} {I : Iface S T} {Cd : GameCodec S G} {rIn : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool)
    (qR : ℕ) (x_in : rIn.denote) (Z : OracleComp (unifSpec + G) Bool) :
    evalTwoStage1 R qR false (fun _ => Z) x_in =
      (R.init.eval (.cons x_in .nil) >>= fun p₀ => dslS2Stage12Run R false qR Z qR p₀.2) := by
  unfold evalTwoStage1 TwoStageCostedReduction.eval1 dslS2Stage12Run
  simp only [bind_assoc]
  refine bind_congr fun ⟨_, _⟩ => bind_congr fun m => ?_
  rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> simp

/-- **2-stage pure-DSL step-WF bundle** for `evalTwoStage1 R_d qR false (fun _ => X) x_in` over an
assumption target `unifSpec + W`. -/
structure Dsl2StepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G} {rIn : Ty S}
    (WF_out : ∀ t : W.Domain, W.Range t → Prop)
    (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (qR : ℕ) (x_in : rIn.denote)
    (R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_in t default
  step_fit :
    ∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WF_out impl Inv →
      ∃ (SInv1 SInv2 : ℕ → R_d.σ.denote → Prop),
        (∀ s₀, Inv s₀ →
          ∀ p ∈ support ((simulateQ impl (R_d.init.eval (.cons x_in .nil))).run s₀),
            SInv1 qR p.1.2 ∧ Inv p.2) ∧
        (∀ b sR s, Inv s →
          ∀ p ∈ support ((simulateQ impl (R_d.chDone.eval (.cons sR (.cons b .nil)))).run s),
            Inv p.2) ∧
        (∀ b sR s, Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.finish.eval (.cons sR (.cons b (.cons () .nil))))).run s),
            Inv p.2) ∧
        (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR s, SInv1 (fuel' + 1) sR → Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s),
            Inv p.2 ∧
            match p.1 with
            | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ SInv1 fuel' sR'
            | .inr (_, pv, sR₁) =>
                ∀ r ∈ support
                    ((simulateQ impl
                      (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil))))).run p.2),
                  WF_in t (Cd.rdec t r.1.1) ∧ SInv2 qR r.1.2 ∧ Inv r.2) ∧
        (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR s, SInv2 (fuel' + 1) sR → Inv s →
          ∀ p ∈ support
              ((simulateQ impl (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s),
            WF_in t (Cd.rdec t p.1.1) ∧ SInv2 fuel' p.1.2 ∧ Inv p.2)

/-- **2-stage pure-DSL `AdvEqW` congruence** for `evalTwoStage1 R_d qR false`. -/
theorem twoStageRed_advEqW_of_stepWF {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G} {rIn : Ty S}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_out : ∀ t : W.Domain, W.Range t → Prop}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qR : ℕ} {x_in : rIn.denote}
    {R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    (hStep : Dsl2StepWF WF_out WF_in Q_in qR x_in R_d)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    AdvEqW WF_out
      (evalTwoStage1 R_d qR false (fun _ => X) x_in)
      (evalTwoStage1 R_d qR false (fun _ => X') x_in) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨SInv1, SInv2, hInit, _, _, hPre, hPost⟩ := hStep.step_fit hFit
  rw [evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X,
      evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X',
      simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, sR₀⟩, s₁⟩ hp₀ => ?_
  obtain ⟨hsR₀, hs₁⟩ := hInit s₀ hs₀ _ hp₀
  let M : S2Mach G Bool Bool R_d.σ.denote σ :=
    { dflt := false, qR := qR
      coin := fun u s => (simulateQ impl (advCoin W u)).run s
      done1 := fun b sR s => do
        let (_, s') ← (simulateQ impl (R_d.chDone.eval (.cons sR (.cons b .nil)))).run s
        (simulateQ impl (R_d.finish.eval (.cons sR (.cons b (.cons () .nil))))).run s'
      fin := fun b sR s =>
        (simulateQ impl (R_d.finish.eval (.cons sR (.cons b (.cons () .nil))))).run s
      stepPre := fun t sR s => do
        let (res, s') ← (simulateQ impl (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s
        match res with
        | .inl (ans, sR') => pure (.inl (Cd.rdec t ans, sR'), s')
        | .inr (_, pv, sR₁) =>
            (fun r => (.inr (Cd.rdec t r.1.1, r.1.2), r.2)) <$>
              (simulateQ impl (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil))))).run s'
      stepPost := fun t sR s =>
        (fun p => ((Cd.rdec t p.1.1, p.1.2), p.2)) <$>
          (simulateQ impl (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil)))).run s }
  let run2 := fun oa fuel sR s => (simulateQ impl (dslS2PostRun R_d false oa fuel sR)).run s
  let run1 := fun oa fuel sR s => (simulateQ impl (dslS2Stage12Run R_d false qR oa fuel sR)).run s
  have hStage2 : ∀ oa fuel sR s,
      ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ run2 oa fuel sR s :=
    M.loopImpl_stage2 run2
      (fun b _ sR s => by simp [run2, dslS2PostRun, runFuel, M])
      (fun u k fuel sR s => by
        dsimp only [run2, dslS2PostRun]; rw [runFuel, construct_query_bind]; dsimp only
        rw [hIU u, bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k sR s => by
        dsimp only [run2, dslS2PostRun]; rw [runFuel, construct_query_bind]; simp [M])
      (fun t k fuel' sR s => by
        dsimp only [run2, dslS2PostRun, M]; rw [runFuel, construct_query_bind]; dsimp only
        rw [bind_assoc, simulateQ_bind, StateT.run_bind, bind_map_left]; rfl)
  have hStage1 : ∀ Z, ((simulateQ M.loopImpl Z).run (.stage1 qR sR₀ s₁) >>= M.finishPost) =ᵈ
      run1 Z qR sR₀ s₁ := fun Z =>
    M.loopImpl_stage1 run1 run2 hStage2
      (fun b _ sR s => by
        simp [run1, dslS2Stage12Run, TwoStageCostedReduction.run1, TwoStageCostedReduction.eval2, M])
      (fun u k fuel sR s => by
        dsimp only [run1, dslS2Stage12Run]
        rw [TwoStageCostedReduction.run1, construct_query_bind]; dsimp only
        rw [hIU u, bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k sR s => by
        dsimp only [run1, dslS2Stage12Run]
        rw [TwoStageCostedReduction.run1, construct_query_bind]
        simp [TwoStageCostedReduction.eval2, M])
      (fun t k fuel' sR s => by
        dsimp only [run1, dslS2Stage12Run, M]
        rw [TwoStageCostedReduction.run1, construct_query_bind]; dsimp only
        rw [bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun ⟨res, s'⟩ => ?_
        rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
        · rw [pure_bind]; rfl
        · simp only [bind_map_left, pure_bind, TwoStageCostedReduction.eval2, dslS2PostRun, run2,
            simulateQ_bind, StateT.run_bind])
      Z qR sR₀ s₁
  refine M.congr (fun fuel sR s => SInv1 fuel sR ∧ Inv s) (fun fuel sR s => SInv2 fuel sR ∧ Inv s)
    (fun u s => hc u s)
    (fun _ _ s u p hL hp => ⟨hL.1, hFit.coin_inv u s hL.2 p (by simpa [M, advCoin] using hp)⟩)
    (fun _ _ s u p hL hp => ⟨hL.1, hFit.coin_inv u s hL.2 p (by simpa [M, advCoin] using hp)⟩)
    (fun fuel' hlt t ht sR s hL p hp => by
      dsimp only [M] at hp; rw [mem_support_bind_iff] at hp; obtain ⟨⟨res, s'⟩, hres, hp⟩ := hp
      have hres' := hPre fuel' hlt t ht sR s hL.1 hL.2 (res, s') hres
      rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hres'.2.1, hres'.2.2, hres'.1⟩
      · rw [support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp
        obtain ⟨hwf, hinv2, hinvS⟩ := hres'.2 r hr; exact ⟨hwf, hinv2, hinvS⟩)
    (fun fuel' hlt t ht sR s hL p hp => by
      dsimp only [M] at hp; rw [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hwf, hinv2, hinvS⟩ := hPost fuel' hlt t ht sR s hL.1 hL.2 q hq
      exact ⟨hwf, hinv2, hinvS⟩)
    hStep.default_fit ⟨hsR₀, hs₁⟩ hStage1 hGX' hXX'

/-- **2-stage pure-DSL coin-only step-WF bundle** for `evalTwoStage1 R_d qR false (fun _ => X) x_in`
over `unifSpec` (`PrgEq`). -/
structure Dsl2CoinStepWF {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S unifSpec}
    {Cd : GameCodec S G} {rIn : Ty S}
    (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (qR : ℕ) (x_in : rIn.denote)
    (R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_in t default
  step_fit :
    ∃ (SInv1 SInv2 : ℕ → R_d.σ.denote → Prop),
      (∀ p ∈ support (R_d.init.eval (.cons x_in .nil)), SInv1 qR p.2) ∧
      (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR, SInv1 (fuel' + 1) sR →
        ∀ res ∈ support (R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil))),
          match res with
          | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ SInv1 fuel' sR'
          | .inr (_, pv, sR₁) =>
              ∀ r ∈ support (R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))),
                WF_in t (Cd.rdec t r.1) ∧ SInv2 qR r.2) ∧
      (∀ fuel', fuel' < qR → ∀ t, Q_in t → ∀ sR, SInv2 (fuel' + 1) sR →
        ∀ r ∈ support (R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil))),
          WF_in t (Cd.rdec t r.1) ∧ SInv2 fuel' r.2)

/-- **2-stage pure-DSL `PrgEq` congruence** for coin-target reductions (`prgRedZero`, `prgRedAuth`). -/
theorem twoStageRed_prgEq_of_stepWF {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S unifSpec}
    {Cd : GameCodec S G} {rIn : Ty S}
    (hIU : ∀ u, I.fwdU u = (liftM (unifSpec.query u) : ProbComp (unifSpec.Range u)))
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qR : ℕ}
    {R_d : TwoStageCostedReduction O I G Cd rIn .unit .bool .unit .unit .bool}
    (hStep : ∀ x_in : rIn.denote, Dsl2CoinStepWF WF_in Q_in qR x_in R_d)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    PrgEq
      (fun x_in => evalTwoStage1 R_d qR false (fun _ => X) x_in)
      (fun x_in => evalTwoStage1 R_d qR false (fun _ => X') x_in) := by
  intro x_in; dsimp only
  let hs := hStep x_in
  obtain ⟨SInv1, SInv2, hInit, hPre, hPost⟩ := hs.step_fit
  rw [evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X,
      evalTwoStage1_eq_init_bind_stage12 R_d qR x_in X']
  refine evalDistEq_bind_of_support _ fun ⟨_, sR₀⟩ hp₀ => ?_
  have hsR₀ : SInv1 qR sR₀ := hInit _ hp₀
  let M : S2Mach G Bool Bool R_d.σ.denote Unit :=
    { dflt := false, qR := qR
      coin := fun u _ => (fun v => (v, ())) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      done1 := fun b sR _ => (fun o => (o, ())) <$> do
        let _ ← R_d.chDone.eval (.cons sR (.cons b .nil))
        R_d.finish.eval (.cons sR (.cons b (.cons () .nil)))
      fin := fun b sR _ => (fun o => (o, ())) <$> R_d.finish.eval (.cons sR (.cons b (.cons () .nil)))
      stepPre := fun t sR _ => do
        let res ← R_d.handlePre.eval (.cons sR (.cons (Cd.qenc t) .nil))
        match res with
        | .inl (ans, sR') => pure (.inl (Cd.rdec t ans, sR'), ())
        | .inr (_, pv, sR₁) =>
            (fun r => (.inr (Cd.rdec t r.1, r.2), ())) <$>
              R_d.resume.eval (.cons sR₁ (.cons pv (.cons () .nil)))
      stepPost := fun t sR _ =>
        (fun p => ((Cd.rdec t p.1, p.2), ())) <$>
          R_d.handlePost.eval (.cons sR (.cons (Cd.qenc t) .nil)) }
  let run2 := fun oa fuel sR (_ : Unit) => (fun o => (o, ())) <$> dslS2PostRun R_d false oa fuel sR
  let run1 := fun oa fuel sR (_ : Unit) => (fun o => (o, ())) <$> dslS2Stage12Run R_d false qR oa fuel sR
  have hStage2 : ∀ oa fuel sR s,
      ((simulateQ M.loopImpl oa).run (.stage2 fuel sR s) >>= M.finishPost) =ᵈ run2 oa fuel sR s :=
    M.loopImpl_stage2 run2
      (fun b _ sR _ => by simp [run2, dslS2PostRun, runFuel, M])
      (fun u k fuel sR _ => by
        dsimp only [run2, dslS2PostRun, M]; rw [runFuel, construct_query_bind]; dsimp only
        rw [hIU u, bind_assoc, ProbComp.uniformFin_def, map_bind, bind_map_left]; rfl)
      (fun t k sR _ => by
        dsimp only [run2, dslS2PostRun, M]; rw [runFuel, construct_query_bind]; simp)
      (fun t k fuel' sR _ => by
        dsimp only [run2, dslS2PostRun, M]; rw [runFuel, construct_query_bind]; dsimp only
        rw [bind_assoc, map_bind, bind_map_left]; rfl)
  have hStage1 : ∀ Z, ((simulateQ M.loopImpl Z).run (.stage1 qR sR₀ ()) >>= M.finishPost) =ᵈ
      run1 Z qR sR₀ () := fun Z =>
    M.loopImpl_stage1 run1 run2 hStage2
      (fun b _ sR _ => by
        simp [run1, dslS2Stage12Run, TwoStageCostedReduction.run1, TwoStageCostedReduction.eval2, M])
      (fun u k fuel sR _ => by
        dsimp only [run1, dslS2Stage12Run, M]
        rw [TwoStageCostedReduction.run1, construct_query_bind]; dsimp only
        rw [hIU u, bind_assoc, ProbComp.uniformFin_def, map_bind, bind_map_left]; rfl)
      (fun t k sR _ => by
        dsimp only [run1, dslS2Stage12Run, M]
        rw [TwoStageCostedReduction.run1, construct_query_bind]
        simp [TwoStageCostedReduction.eval2])
      (fun t k fuel' sR _ => by
        dsimp only [run1, dslS2Stage12Run, M]
        rw [TwoStageCostedReduction.run1, construct_query_bind]; dsimp only
        rw [bind_assoc, map_bind, bind_assoc]
        refine bind_congr fun res => ?_
        rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
        · rw [pure_bind]; rfl
        · simp [bind_map_left, TwoStageCostedReduction.eval2, dslS2PostRun, run2, map_bind])
      Z qR sR₀ ()
  have hEq := M.congr (fun fuel sR _ => SInv1 fuel sR) (fun fuel sR _ => SInv2 fuel sR)
    (fun _ _ => EvalDistEq.rfl) (fun _ _ _ _ _ hL _ => hL) (fun _ _ _ _ _ hL _ => hL)
    (fun fuel' hlt t ht sR _ hL p hp => by
      dsimp only [M] at hp; rw [mem_support_bind_iff] at hp; obtain ⟨res, hres, hp⟩ := hp
      have hres' := hPre fuel' hlt t ht sR hL res hres
      rcases res with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hres'
      · rw [support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp; exact hres' r hr)
    (fun fuel' hlt t ht sR _ hL p hp => by
      dsimp only [M] at hp; rw [support_map, Set.mem_image] at hp; obtain ⟨q, hq, rfl⟩ := hp
      exact hPost fuel' hlt t ht sR hL q hq)
    hs.default_fit hsR₀ hStage1 hGX' hXX'
  simpa [run1, Functor.map_map] using hEq.map Prod.fst

end DslLoopCongr

/-! ## 3. Deliverable B: Generic RAM `FsCongrW` Bridge -/

section RamCongrBridge

private theorem run_capChalS_advCoin {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    [∀ t, Inhabited (W t)] {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (u : ℕ) (b : Fin 2 → ℕ) (s : σ) :
    (simulateQ (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (advCoin (sessPrimSpec ℓ Pt + W) u)).run (b, s) =
      (fun r => (r.1, (b, r.2))) <$> (simulateQ impl (advCoin W u)).run s := by
  rw [QueryImpl.simulateQ_compose]
  have hub0 : simulateQ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
      (advCoin (sessPrimSpec ℓ Pt + W) u) =
      liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) := by
    simp [advCoin, unifBridge, MainSecurity.TargetWireBridge.toQueryImpl]
  rw [hub0, simulateQ_spec_query]
  have hnb : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ b j = 0 := by
    rintro ⟨j, hj, _⟩; fin_cases j <;> simp [advCls] at hj
  have hdec : capDec (advCls ℓ Pt ιW) (.inl u) b = b := by funext j; fin_cases j <;> rfl
  change (if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ b j = 0 then
      pure (advDflt ℓ Pt W (.inl u), (b, s))
    else (fun p => (p.1, (capDec (advCls ℓ Pt ιW) (.inl u) b, p.2))) <$>
      ((impl ∘ₛ P.simAdv W) (.inl u)).run s) = _
  simp only [hnb, ↓reduceIte, hdec, QueryImpl.apply_compose]; rfl

private theorem run_capChal_advCoin {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (u : ℕ) (b : Fin 1 → ℕ) :
    (simulateQ (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl)
      (advCoin (sessPrimSpec ℓ Pt) u)).run b =
      (fun v => (v, b)) <$> ($[0..u] : ProbComp (Fin (u + 1))) := by
  rw [QueryImpl.simulateQ_compose]
  have hub0 : simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
      (advCoin (sessPrimSpec ℓ Pt) u) =
      liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl u)) := by
    simp [advCoin, unifBridge, MainSecurity.TargetWireBridge.toQueryImpl]
  rw [hub0, simulateQ_spec_query]
  have hnb : ¬ ∃ j : Fin 1, coinCls ℓ Pt j (.inl u) = true ∧ b j = 0 := by
    rintro ⟨j, hj, _⟩; fin_cases j; simp [coinCls] at hj
  have hdec : capDec (coinCls ℓ Pt) (.inl u) b = b := by funext j; fin_cases j; rfl
  change (if ∃ j, coinCls ℓ Pt j (.inl u) = true ∧ b j = 0 then
      pure (coinDflt ℓ Pt (.inl u), b)
    else (fun v => (v, capDec (coinCls ℓ Pt) (.inl u) b)) <$> P.simCoin (.inl u)) = _
  simp only [hnb, ↓reduceIte, hdec]; rw [ProbComp.uniformFin_def]; rfl

private theorem coinUnif_capChalS_adv {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [∀ t, Inhabited (W t)]
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)}
    (hc : CoinUnif (advCoin W) impl) :
    CoinUnif (advCoin (sessPrimSpec ℓ Pt + W))
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl) := by
  intro n ⟨b, s⟩
  rw [run_capChalS_advCoin]
  simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, (b, p.2)))

private theorem coinUnif_capChal_coin {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : SessPrimArgs ℓ Pt) :
    CoinUnif (advCoin (sessPrimSpec ℓ Pt))
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl) := by
  intro n b; rw [run_capChal_advCoin]

private inductive RamS1State (aOut : Type) (r : Nat) (σ : Type) : Type
  | halted (b : aOut) (snap : RAMSnapshot r) (s : σ)
  | live (fuel : Nat) (snap : RAMSnapshot r) (s : σ)

private def ramS1Extract {aOut : Type} {r : Nat} {σ : Type} :
    aOut × RamS1State aOut r σ → (aOut × RAMSnapshot r) × σ
  | (_, .halted b snap s) => ((b, snap), s)
  | (a, .live _ snap s) => ((a, snap), s)

private def ramS1LoopImpl {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {σ : Type} (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + G) (StateT (RamS1State aOut r σ) ProbComp)
  | .inl u => fun
      | .halted b snap s => (fun v => (v, .halted b snap s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .live fuel snap s =>
          (fun p => (p.1, .live fuel snap p.2)) <$> (simulateQ impl (advCoin W_chal u)).run s
  | .inr t => fun
      | .halted b snap s => pure (default, .halted b snap s)
      | .live 0 snap s => pure (default, .halted cAOut.defaultVal snap s)
      | .live (fuel' + 1) snap s =>
          (fun p => (game.decR t p.1.1, .live fuel' p.1.2 p.2)) <$>
            (simulateQ impl (evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap
              (game.encQ t))).run s

private theorem coinUnif_ramS1LoopImpl {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {σ : Type} {impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp)}
    (hc : CoinUnif (advCoin W_chal) impl) :
    CoinUnif (advCoin G) (ramS1LoopImpl w M handleP tStep game cAOut impl) := by
  intro n st
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨b, snap, s⟩ | ⟨fuel, snap, s⟩
  · exact EvalDistEq.rfl
  · change ((fun p => (p.1, RamS1State.live fuel snap p.2)) <$>
        (simulateQ impl (advCoin W_chal n)).run s) =ᵈ
      ((fun u => (u, RamS1State.live fuel snap s)) <$> $[0..n])
    simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, RamS1State.live fuel snap p.2))

private theorem ramS1LoopImpl_halted {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {σ : Type} (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (b : aOut) (snap : RAMSnapshot r) (s : σ) :
    ramS1Extract <$> (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) oa).run
        (.halted b snap s) =ᵈ
      (pure ((b, snap), s) : ProbComp ((aOut × RAMSnapshot r) × σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => change ramS1Extract <$> (pure (_, RamS1State.halted b snap s) : ProbComp _) =ᵈ _; simp [ramS1Extract]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rcases q with u | t
    · change ramS1Extract <$> (((fun v => (v, RamS1State.halted b snap s)) <$> $[0..u]) >>=
          fun p => (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) (k p.1)).run p.2) =ᵈ _
      rw [bind_map_left, map_bind]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u _)
    · change ramS1Extract <$> ((pure (default, RamS1State.halted b snap s) : ProbComp _) >>=
          fun p => (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) (k p.1)).run p.2) =ᵈ _
      rw [pure_bind]; exact ih default

private theorem ramS1LoopImpl_live {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [∀ t, Inhabited (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {σ : Type} (impl : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot r) (s : σ) :
    ramS1Extract <$> (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) oa).run
        (.live fuel snap s) =ᵈ
      (simulateQ impl
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap)).run s := by
  induction oa using OracleComp.inductionOn generalizing fuel snap s with
  | pure b =>
    change ramS1Extract <$> (pure (b, RamS1State.live fuel snap s) : ProbComp _) =ᵈ _
    simp [runRAMHandleLoop, ramS1Extract]
  | query_bind q k ih =>
    rcases q with u | t
    · rw [runRAMHandleLoop, construct_query_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      change ramS1Extract <$> (((fun p => (p.1, RamS1State.live fuel snap p.2)) <$>
            (simulateQ impl (advCoin W_chal u)).run s) >>=
          fun p => (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) (k p.1)).run p.2) =ᵈ _
      rw [bind_map_left, map_bind]; exact EvalDistEq.rfl.bind fun p => ih p.1 fuel snap p.2
    · cases fuel with
      | zero =>
        rw [runRAMHandleLoop, construct_query_bind]
        simp only [simulateQ_pure, StateT.run_pure, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        change ramS1Extract <$> ((pure (default, RamS1State.halted cAOut.defaultVal snap s) : ProbComp _) >>=
            fun p => (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) (k p.1)).run p.2) =ᵈ _
        rw [pure_bind]
        exact ramS1LoopImpl_halted w M handleP tStep game cAOut impl (k default) cAOut.defaultVal snap s
      | succ fuel' =>
        rw [runRAMHandleLoop, construct_query_bind]
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        change ramS1Extract <$> (((fun p => (game.decR t p.1.1, RamS1State.live fuel' p.1.2 p.2)) <$>
              (simulateQ impl (evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap
                (game.encQ t))).run s) >>=
            fun p => (simulateQ (ramS1LoopImpl w M handleP tStep game cAOut impl) (k p.1)).run p.2) =ᵈ _
        rw [bind_map_left, map_bind]
        exact EvalDistEq.rfl.bind fun p => ih (game.decR t p.1.1) fuel' p.1.2 p.2

/-- Shared RAM 2-stage congruence helper for both `runAdv2` and `runCoin2`. -/
private def ramS2PostRun {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out) (x₂ : In₂)
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + W_chal) Out := do
  let (b, snap₂) ← runRAMHandleLoop (W_chal := W_chal) wd M R.handlePostP
    (stepFuel wd R.tPost R.tPostK wt.game) wt.game wt.cAOut oa fuel snap
  let (outBits, _) ← evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap₂
    (wt.cAOut.encode b ++ wt.cIn₂.encode x₂)
  pure (wt.cOut.decodeOut outBits)

private def ramS2Stage12Run {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn aOut Out) (x₂ : In₂) (qFuel₂ : Nat)
    (oa : OracleComp (unifSpec + G) aOut) (fuel : Nat) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + W_chal) Out := do
  let r ← runRAMStage1Loop (W_chal₁ := W_chal) wd M R.handlePreP
    (stepFuel wd R.tPre R.tPreK wt.game) R.chDoneP R.tCD wt.game wt.cCh wt.cAOut oa fuel snap
  R.eval2Kernel wd M wt r.2 x₂ qFuel₂

private theorem ramS2_congr_kernel {ιG ιW ιT : Type} {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
    {W_chal : OracleSpec ιW} {T : OracleSpec ιT} {In₁ Ch In₂ aIn : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (wt : TwoStageWireSpec G W_chal W_chal T In₁ Ch In₂ aIn Bool Bool) (x₂ : In₂) (qF : Nat)
    {σ : Type} (chal : QueryImpl (unifSpec + W_chal) (StateT σ ProbComp))
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    (LInv1 LInv2 : ℕ → RAMSnapshot R.r → σ → Prop)
    (hc : CoinUnif (advCoin W_chal) chal)
    (hCoin1 : ∀ fuel snap s u p, LInv1 fuel snap s →
      p ∈ support ((simulateQ chal (advCoin W_chal u)).run s) → LInv1 fuel snap p.2)
    (hCoin2 : ∀ fuel snap s u p, LInv2 fuel snap s →
      p ∈ support ((simulateQ chal (advCoin W_chal u)).run s) → LInv2 fuel snap p.2)
    (hPre : ∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap s, LInv1 (fuel' + 1) snap s →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s),
        match p.1.1 with
        | true :: _ =>
            ∀ r ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes
                p.1.2 (wt.cIn₂.encode x₂))).run p.2),
              WF_in t (wt.game.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
        | false :: respBits => WF_in t (wt.game.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
        | [] => WF_in t (wt.game.decR t []) ∧ LInv1 fuel' p.1.2 p.2)
    (hPost : ∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap s, LInv2 (fuel' + 1) snap s →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePostP
          (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t))).run s),
        WF_in t (wt.game.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)
    (hdflt : ∀ t, WF_in t default)
    {snap₀ : RAMSnapshot R.r} {s₀ : σ} (hInit : LInv1 qF snap₀ s₀)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X') (hXX' : AdvEqW WF_in X X') :
    (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF X qF snap₀)).run s₀ =ᵈ
      (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF X' qF snap₀)).run s₀ := by
  let S : S2Mach G Bool Bool (RAMSnapshot R.r) σ :=
    { dflt := wt.cAOut.defaultVal, qR := qF
      coin := fun u s => (simulateQ chal (advCoin W_chal u)).run s
      done1 := fun b snap s => do
        let p ← (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.chDoneP R.tCD snap
          (wt.cAOut.encode b))).run s
        (fun q => (wt.cOut.decodeOut q.1.1, q.2)) <$>
          (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin p.1.2
            (wt.cAOut.encode b ++ wt.cIn₂.encode x₂))).run p.2
      fin := fun b snap s =>
        (fun q => (wt.cOut.decodeOut q.1.1, q.2)) <$>
          (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap
            (wt.cAOut.encode b ++ wt.cIn₂.encode x₂))).run s
      stepPre := fun t snap s => do
        let p ← (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK wt.game t) snap (wt.game.encQ t))).run s
        match p.1.1 with
        | true :: _ =>
            (fun r => (.inr (wt.game.decR t r.1.1, r.1.2), r.2)) <$>
              (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.resumeP R.tRes p.1.2
                (wt.cIn₂.encode x₂))).run p.2
        | false :: respBits => pure (.inl (wt.game.decR t respBits, p.1.2), p.2)
        | [] => pure (.inl (wt.game.decR t [], p.1.2), p.2)
      stepPost := fun t snap s =>
        (fun p => ((wt.game.decR t p.1.1, p.1.2), p.2)) <$>
          (simulateQ chal (evalRAMPhase (spec := W_chal) wd M R.handlePostP
            (stepFuel wd R.tPost R.tPostK wt.game t) snap (wt.game.encQ t))).run s }
  let run2 := fun oa fuel snap s => (simulateQ chal (ramS2PostRun R wd M wt x₂ oa fuel snap)).run s
  let run1 := fun oa fuel snap s => (simulateQ chal (ramS2Stage12Run R wd M wt x₂ qF oa fuel snap)).run s
  have hStage2 : ∀ oa fuel snap s,
      ((simulateQ S.loopImpl oa).run (.stage2 fuel snap s) >>= S.finishPost) =ᵈ run2 oa fuel snap s :=
    S.loopImpl_stage2 run2
      (fun b _ snap s => by simp [run2, ramS2PostRun, runRAMHandleLoop, S, map_eq_bind_pure_comp])
      (fun u k fuel snap s => by
        dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind]
        rw [bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k snap s => by
        dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind]
        simp [map_eq_bind_pure_comp])
      (fun t k fuel' snap s => by
        dsimp only [run2, ramS2PostRun, S]; rw [runRAMHandleLoop, construct_query_bind]
        rw [bind_assoc, simulateQ_bind, StateT.run_bind, bind_map_left]; rfl)
  have hStage1 : ∀ Z, ((simulateQ S.loopImpl Z).run (.stage1 qF snap₀ s₀) >>= S.finishPost) =ᵈ
      run1 Z qF snap₀ s₀ := fun Z =>
    S.loopImpl_stage1 run1 run2 hStage2
      (fun b _ snap s => by
        simp [run1, ramS2Stage12Run, runRAMStage1Loop, TwoStageRAMTransducer.eval2Kernel, S,
          map_eq_bind_pure_comp])
      (fun u k fuel snap s => by
        dsimp only [run1, ramS2Stage12Run, S]; rw [runRAMStage1Loop, construct_query_bind]
        rw [bind_assoc, simulateQ_bind, StateT.run_bind]; rfl)
      (fun t k snap s => by
        dsimp only [run1, ramS2Stage12Run, S]; rw [runRAMStage1Loop, construct_query_bind]
        simp [TwoStageRAMTransducer.eval2Kernel, map_eq_bind_pure_comp])
      (fun t k fuel' snap s => by
        dsimp only [run1, ramS2Stage12Run, S]
        rw [runRAMStage1Loop, construct_query_bind, bind_assoc, simulateQ_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun ⟨⟨bits, snap'⟩, s'⟩ => ?_
        rcases bits with _ | ⟨_ | _, tl⟩
        · rw [pure_bind]; rfl
        · rw [pure_bind]; rfl
        · simp only [bind_map_left, TwoStageRAMTransducer.eval2Kernel, ramS2PostRun, run2,
            pure_bind, simulateQ_bind, StateT.run_bind])
      Z qF snap₀ s₀
  exact S.congr LInv1 LInv2 hc hCoin1 hCoin2
    (fun fuel' hlt t ht snap s hL q hq => by
      dsimp only [S] at hq; rw [mem_support_bind_iff] at hq; obtain ⟨p, hp, hq⟩ := hq
      have hp' := hPre fuel' hlt t ht snap s hL p hp
      rcases hbits : p.1.1 with _ | ⟨_ | _, tl⟩
      · rw [hbits] at hp' hq; rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hp'
      · rw [hbits] at hp' hq; rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hp'
      · rw [hbits] at hp' hq; rw [support_map, Set.mem_image] at hq; obtain ⟨r, hr, rfl⟩ := hq
        exact hp' r hr)
    (fun fuel' hlt t ht snap s hL q hq => by
      dsimp only [S] at hq; rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact hPost fuel' hlt t ht snap s hL p hp)
    hdflt hInit hStage1 hGX' hXX'

/-- **Self-contained 1-stage RAM step-WF predicate (`RamAdv1CongrOK`)** for `runAdv`. -/
@[expose] def RamAdv1CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : OracleRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let wt := advWire ℓ Pt W g () ()
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ LInv : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop,
      (∀ fuel snap b s u q, LInv fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
              (RAMSnapshot.empty R_ram.r) (wt.cIn.encode ()))).run (![qOut, cc], s₀)),
          LInv qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handleP
              (stepFuel w R_ram.tStep R_ram.tStepK g t) snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv fuel' p.1.2 p.2)

/-- **`RamAdv1CongrOK` implies `AdvEqW` congruence of `runAdv`.** -/
theorem ramAdv1CongrOK_advEqW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG ιW : Type} {P : SessPrimArgs ℓ Pt}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G}
    {w qF qOut cc : ℕ} {R_ram : OracleRAMTransducer}
    (hOK : RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    AdvEqW WFit
      (runAdv P W g () () w qF qOut cc R_ram (fun _ => X) ())
      (runAdv P W g () () w qF qOut cc R_ram (fun _ => X') ()) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨LInv, hCoin, hInit, hStep⟩ := hOK impl Inv hc hFit
  let wt := advWire ℓ Pt W g () ()
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      (simulateQ impl (runAdv P W g () () w qF qOut cc R_ram (fun _ => Z) ())).run s₀ =
        (fun p => (p.1, p.2.2)) <$>
          (simulateQ chal (R_ram.evalKernel w RAMMacros.none wt (fun _ => Z) () qF)).run
            (![qOut, cc], s₀) := fun Z => by
    unfold runAdv OracleRAMTransducer.eval
    rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, ← QueryImpl.simulateQ_compose]; rfl
  rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (fun (p : Bool × (Fin 2 → ℕ) × σ) => (p.1, p.2.2))
  unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, bs₀⟩ hp₀ => ?_
  have hL₀ : LInv qF snap₀ bs₀ := hInit s₀ hs₀ _ hp₀
  let tStepFn := stepFuel w R_ram.tStep R_ram.tStepK wt.game
  let SInv : RamS1State Bool R_ram.r ((Fin 2 → ℕ) × σ) → Prop
    | .halted _ _ _ => True
    | .live 0 _ _ => True
    | .live (fuel' + 1) snap bs => fuel' < qF ∧ LInv (fuel' + 1) snap bs
  have hLoopFit : ImplWFitOn Q_in WF_in
      (ramS1LoopImpl w RAMMacros.none R_ram.handleP tStepFn wt.game wt.cAOut chal) SInv := by
    refine ⟨fun u st hst q hq => ?_, fun t ht st hst q hq => ?_⟩
    · rcases st with ⟨_, _, _⟩ | ⟨_ | fuel', snap, ⟨b, s⟩⟩
      · dsimp only [ramS1LoopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact trivial
      · dsimp only [ramS1LoopImpl, StateT.run] at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨_, -, rfl⟩ := hq; exact trivial
      · change q ∈ support ((fun p => (p.1, RamS1State.live (fuel' + 1) snap p.2)) <$>
          (simulateQ chal (advCoin (sessPrimSpec ℓ Pt + W) u)).run (b, s)) at hq
        rw [run_capChalS_advCoin, support_map, Set.mem_image] at hq; obtain ⟨_, hp, rfl⟩ := hq
        rw [support_map, Set.mem_image] at hp; obtain ⟨r, hr, rfl⟩ := hp
        exact ⟨hst.1, hCoin (fuel' + 1) snap b s u r hst.2 hr⟩
    · rcases st with ⟨b, snap, bs⟩ | ⟨_ | fuel', snap, bs⟩
      · change q ∈ support (pure (default, RamS1State.halted b snap bs)) at hq
        rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact ⟨hdflt t, trivial⟩
      · change q ∈ support (pure (default, RamS1State.halted wt.cAOut.defaultVal snap bs)) at hq
        rw [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact ⟨hdflt t, trivial⟩
      · change q ∈ support ((fun p => (wt.game.decR t p.1.1, RamS1State.live fuel' p.1.2 p.2)) <$>
          (simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.handleP (tStepFn t) snap (wt.game.encQ t))).run bs) at hq
        rw [support_map, Set.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        obtain ⟨hwf, hinv'⟩ := hStep fuel' hst.1 t ht snap bs hst.2 p hp
        cases fuel' with
        | zero => exact ⟨hwf, trivial⟩
        | succ f'' => exact ⟨hwf, Nat.lt_trans (Nat.lt_succ_self f'') hst.1, hinv'⟩
  have hInitSt : SInv (.live qF snap₀ bs₀) := by
    cases qF with | zero => exact trivial | succ qF' => exact ⟨Nat.lt_succ_self qF', hL₀⟩
  have hDist := (advEqW_of_allGameQueries (fun _ => default) hdflt hGX' hXX'
    (ramS1LoopImpl w RAMMacros.none R_ram.handleP tStepFn wt.game wt.cAOut chal) SInv
    (coinUnif_ramS1LoopImpl _ _ _ _ _ _ (coinUnif_capChalS_adv P W hc)) hLoopFit
    (.live qF snap₀ bs₀) hInitSt).map ramS1Extract
  have hLoop := (ramS1LoopImpl_live w RAMMacros.none R_ram.handleP tStepFn wt.game wt.cAOut chal X
      qF snap₀ bs₀).symm.trans
    (hDist.trans (ramS1LoopImpl_live w RAMMacros.none R_ram.handleP tStepFn wt.game wt.cAOut chal
      X' qF snap₀ bs₀))
  exact EvalDistEq.bind hLoop fun _ => EvalDistEq.rfl

/-- **Self-contained 2-stage assumption-target RAM step-WF predicate (`RamAdv2CongrOK`)** for `runAdv2`. -/
@[expose] def RamAdv2CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let wt := advWire2 ℓ Pt W g () ()
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop),
      (∀ fuel snap b s u q, LInv1 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv1 fuel snap (b, q.2)) ∧
      (∀ fuel snap b s u q, LInv2 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv2 fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
              (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode ()))).run (![qOut, cc], s₀)),
          LInv1 qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv1 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handlePreP
              (stepFuel w R_ram.tPre R_ram.tPreK g t) snap (g.encQ t))).run bs),
          match p.1.1 with
          | true :: _ =>
              ∀ r ∈ support ((simulateQ chal
                  (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.resumeP
                    R_ram.tRes p.1.2 (wt.cIn₂.encode ()))).run p.2),
                WF_in t (g.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
          | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
          | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv2 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.handlePostP
              (stepFuel w R_ram.tPost R_ram.tPostK g t) snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

/-- **`RamAdv2CongrOK` implies `AdvEqW` congruence of `runAdv2`.** -/
theorem ramAdv2CongrOK_advEqW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG ιW : Type} {P : SessPrimArgs ℓ Pt}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G}
    {w qF qOut cc : ℕ} {R_ram : TwoStageRAMTransducer}
    (hOK : RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    AdvEqW WFit
      (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => X) ())
      (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => X') ()) := by
  intro σ impl Inv hc hFit s₀ hs₀
  obtain ⟨LInv1, LInv2, hCoin1, hCoin2, hInit, hPre, hPost⟩ := hOK impl Inv hc hFit
  let wt := advWire2 ℓ Pt W g () ()
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      (simulateQ impl (runAdv2 P W g () () w qF qOut cc R_ram (fun _ => Z) ())).run s₀ =
        (fun p => (p.1, p.2.2)) <$>
          (simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
                (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode ()) >>= fun p₀ =>
              ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2)).run (![qOut, cc], s₀) := by
    intro Z
    have hK : (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) () qF >>= fun r =>
        R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF) =
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
          (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode ()) >>= fun p₀ =>
        ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2) := by
      unfold TwoStageRAMTransducer.eval1Kernel ramS2Stage12Run; rw [bind_assoc]
    unfold runAdv2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
    change (simulateQ impl (simulateQ (P.simAdv W) (capQ (advCls ℓ Pt ιW) ![qOut, cc]
      (advDflt ℓ Pt W) (simulateQ (unifBridge _).toQueryImpl
        (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) () qF) >>= fun r =>
        simulateQ (unifBridge _).toQueryImpl
          (R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF))))).run s₀ = _
    rw [← simulateQ_bind, hK, ← QueryImpl.simulateQ_compose, run_simulateQ_capQ,
      ← QueryImpl.simulateQ_compose]
  rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (fun (p : Bool × (Fin 2 → ℕ) × σ) => (p.1, p.2.2))
  simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, bs₀⟩ hp₀ =>
    ramS2_congr_kernel R_ram w RAMMacros.none wt () qF chal LInv1 LInv2
      (coinUnif_capChalS_adv P W hc)
      (fun fuel snap ⟨b, s⟩ u p hL hp => by
        rw [run_capChalS_advCoin, support_map, Set.mem_image] at hp
        obtain ⟨r, hr, rfl⟩ := hp; exact hCoin1 fuel snap b s u r hL hr)
      (fun fuel snap ⟨b, s⟩ u p hL hp => by
        rw [run_capChalS_advCoin, support_map, Set.mem_image] at hp
        obtain ⟨r, hr, rfl⟩ := hp; exact hCoin2 fuel snap b s u r hL hr)
      hPre hPost hdflt (hInit s₀ hs₀ _ hp₀) hGX' hXX'

/-- **Self-contained 2-stage coin-target RAM step-WF predicate (`RamCoin2CongrOK`)** for `runCoin2`. -/
@[expose] def RamCoin2CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG : Type} (P : SessPrimArgs ℓ Pt)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (g : GameWireCodec G)
    {In : Type} [BitCodec In] (x : In)
    (w qF cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  let wt := coinWire2 ℓ Pt g x ()
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 1 → ℕ) → Prop),
    (∀ p ∈ support ((simulateQ chal
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.initP R_ram.tInit
          (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode x))).run ![cc]),
      LInv1 qF p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv1 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal
          (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.handlePreP
            (stepFuel w R_ram.tPre R_ram.tPreK g t) snap (g.encQ t))).run b),
        match p.1.1 with
        | true :: _ =>
            ∀ r ∈ support ((simulateQ chal
                (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.resumeP
                  R_ram.tRes p.1.2 (wt.cIn₂.encode ()))).run p.2),
              WF_in t (g.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
        | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
        | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv2 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal
          (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.handlePostP
            (stepFuel w R_ram.tPost R_ram.tPostK g t) snap (g.encQ t))).run b),
        WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

/-- **`RamCoin2CongrOK` implies `PrgEq` congruence of `runCoin2`.** -/
theorem ramCoin2CongrOK_prgEq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG : Type} {P : SessPrimArgs ℓ Pt}
    {G : OracleSpec ιG} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G}
    {In : Type} [BitCodec In]
    {w qF cc : ℕ} {R_ram : TwoStageRAMTransducer}
    (hOK : ∀ x : In, RamCoin2CongrOK P WF_in Q_in g x w qF cc R_ram)
    (hdflt : ∀ t, WF_in t default)
    {X X' : OracleComp (unifSpec + G) Bool}
    (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_in X X') :
    PrgEq
      (fun x : In => runCoin2 P g x () w qF cc R_ram (fun _ => X) x)
      (fun x : In => runCoin2 P g x () w qF cc R_ram (fun _ => X') x) := by
  intro x
  obtain ⟨LInv1, LInv2, hInit, hPre, hPost⟩ := hOK x
  let wt := coinWire2 ℓ Pt g x ()
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  have hUnfold : ∀ Z : OracleComp (unifSpec + G) Bool,
      runCoin2 P g x () w qF cc R_ram (fun _ => Z) x =
        Prod.fst <$>
          (simulateQ chal
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.initP R_ram.tInit
                (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode x) >>= fun p₀ =>
              ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2)).run ![cc] := by
    intro Z
    have hK : (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) x qF >>= fun r =>
        R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF) =
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R_ram.initP R_ram.tInit
          (RAMSnapshot.empty R_ram.r) (wt.cIn₁.encode x) >>= fun p₀ =>
        ramS2Stage12Run R_ram w RAMMacros.none wt () qF Z qF p₀.2) := by
      unfold TwoStageRAMTransducer.eval1Kernel ramS2Stage12Run; rw [bind_assoc]
    unfold runCoin2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
    change simulateQ P.simCoin (capQ (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
      (simulateQ (unifBridge _).toQueryImpl
        (R_ram.eval1Kernel w RAMMacros.none wt (fun _ => Z) x qF) >>= fun r =>
        simulateQ (unifBridge _).toQueryImpl
          (R_ram.eval2Kernel w RAMMacros.none wt r.2 () qF))) = _
    rw [← simulateQ_bind, hK, simulateQ_capQ, StateT.run'_eq, ← QueryImpl.simulateQ_compose]
  dsimp only at hInit hPre hPost ⊢
  rw [hUnfold X, hUnfold X']
  refine EvalDistEq.map ?_ (Prod.fst : Bool × (Fin 1 → ℕ) → Bool)
  simp only [simulateQ_bind, StateT.run_bind]
  refine evalDistEq_bind_of_support _ fun ⟨⟨_, snap₀⟩, b₀⟩ hp₀ =>
    ramS2_congr_kernel R_ram w RAMMacros.none wt () qF chal LInv1 LInv2
      (coinUnif_capChal_coin P)
      (fun _ _ _ u p hL hp => by
        rw [run_capChal_advCoin, support_map, Set.mem_image] at hp; obtain ⟨_, -, rfl⟩ := hp; exact hL)
      (fun _ _ _ u p hL hp => by
        rw [run_capChal_advCoin, support_map, Set.mem_image] at hp; obtain ⟨_, -, rfl⟩ := hp; exact hL)
      hPre hPost hdflt (hInit _ hp₀) hGX' hXX'

/-! ### Bridging `FsInstAdv1SimRW` + `DslRedWFit` to `RamAdv1CongrOK` -/

/-- **Bridge from `FsInstAdv1SimRW` + `DslRedWFit` to `RamAdv1CongrOK`**. -/
theorem ramAdv1CongrOK_of_instSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W)
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w qF qOut cc : ℕ}
    {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hs : FsInstAdv1SimRW P WFit hI g K_in w qF cd (reSampR f R))
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hFitR : DslRedWFit WFit WF_in Q_dsl qF R)
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : R.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop,
      (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      RamAdv1CongrOK P W WFit WF_in Q_ram g w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR f R)) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  obtain ⟨hB, hwB, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, _, hdflt, hPrimInl, hPrimRest,
    hChal, hK⟩ := hs
  refine ⟨fun t => Q_in t ∧ Q_dsl t,
    fun X hX => AutoSessRestCongr.allGameQueries_and (hK X hX).2 (hKDsl X hX), ?_⟩
  intro σ impl Inv hcW hFit
  obtain ⟨InvR, hInvRCoin, hInvRInit, hInvRStep⟩ := hFitR.step_fit hFit
  let R_lift : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd .unit .unit .bool .bool :=
    fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f R)
  let wt := advWire ℓ Pt W g () ()
  let ws := wt.withBridge (wireBridgeT J)
  let e := WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)
  have hcompat := pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI
    (show ∀ u, (reSampI I f).fwdU u = _ from hIU)
  let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  let chal := chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
  have hPhaseEq := fun {r} prog fuel snap bs_in =>
    AutoSessRestCongr.evalRAMPhase_transport_bridge (w := w) (r := r) e hcompat chal₀ prog fuel snap bs_in
  have hAnsChal := AutoSessRestCongr.answersInSInvQ_fsCapChalS P hI hIU hdflt hPrimInl hPrimRest hChal hFit
  let s0 := R.handle.queries (fun _ => 1) (fun _ => 0)
  let s1 := R.handle.cost
  let i0 := R.init.queries (fun _ => 1) (fun _ => 0)
  let i1 := R.init.cost
  have hiqOut : i0 + qF * s0 ≤ qOut := by
    dsimp only [CostedReduction.totalQueries, i0, s0] at hqOut ⊢; omega
  have hicc : i1 + qF * s1 ≤ cc := by
    have hmul := Nat.mul_le_mul_left qF
      ((Nat.le_add_right s1 Cd.codecCost).trans (le_max_right I.uCost _))
    dsimp only [CostedReduction.totalCost, i1, s1] at hcc hmul ⊢; omega
  obtain ⟨XI, gI, hXIb⟩ := hh.gInit hB hwB
  obtain ⟨XS, gS, hXSb⟩ := hh.gStep hB hwB
  let LInv : ℕ → RAMSnapshot _ → (Fin 2 → ℕ) × σ → Prop := fun fuel snap bs =>
    Inv bs.2 ∧ fuel * s0 ≤ bs.1 0 ∧ fuel * s1 ≤ bs.1 1 ∧
    ∃ sR : R.σ.denote, InvN fuel snap sR ∧ Reach fuel sR ∧ InvR fuel sR bs.2
  have hLiftPhase : ∀ {Γ t} (cm : Comp (atomicFsOps ℓ Pt P.C P.encT) I Γ t)
      (ρ : Env Γ) (b : Fin 2 → ℕ) (s : σ) (z : t.denote × (Fin 2 → ℕ) × σ),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ b 0 → cm.cost ≤ b 1 →
      z ∈ support ((simulateQ chal₀ ((liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f cm)).eval ρ)).run (b, s)) →
      (z.1, z.2.2) ∈ support ((simulateQ impl (cm.eval ρ)).run s) ∧
        b 0 - cm.queries (fun _ => 1) (fun _ => 0) ≤ z.2.1 0 ∧ b 1 - cm.cost ≤ z.2.1 1 := by
    intro Γ t cm ρ b s z hq0 hc0 hz
    have hQB := AutoSessRestCongr.liftC_advCls_comp_queryBound (fsTblAdv ℓ Pt P.C P.encT W)
      (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W)
      (show ∀ u, (reSampI I f).fwdU u = _ from hIU) (reSampC f cm) ρ
    have hqEq : (reSampC f cm).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
        cm.queries (fun _ => 1) (fun _ => 0) := queries_reSampC f (fun _ => 1) (fun _ => 0) cm
    have hcEq : (reSampC f cm).cost = cm.cost := cost_reSampC f cm
    rw [hqEq, hcEq] at hQB
    have hmb : ∀ j : Fin 2, ![cm.queries (fun _ => 1) (fun _ => 0), cm.cost] j ≤ b j := by
      intro j; fin_cases j <;> simp <;> assumption
    obtain ⟨hSim, hRem⟩ := AutoSessRestCongr.support_capChalS_of_queryBound (advCls ℓ Pt ιW)
      (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) _ _ b s hQB hmb z hz
    rw [QueryImpl.simulateQ_compose, simulateQ_liftC_eval (ansOK_fsTbl_simAdv P W (reSampI I f))] at hSim
    have hDeq : (simulateQ impl ((reSampC f cm).eval ρ)).run s =ᵈ (simulateQ impl (cm.eval ρ)).run s := by
      have hd := eval_reSampC f hf cm ρ; rw [hCoin] at hd; exact hd σ impl hcW s
    rw [OracleComp.support_eq_of_evalDistEq hDeq] at hSim
    exact ⟨hSim, by simpa using hRem 0, by simpa using hRem 1⟩
  refine ⟨LInv, ?_, ?_, ?_⟩
  · intro fuel snap b s u q ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ hq
    have hq' : q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) := hq
    rw [simulateQ_spec_query] at hq'
    exact ⟨hFit.coin_inv u s hInvS q hq', hb0, hb1, sR, hInvN, hRch,
      hInvRCoin fuel u sR s q hInvR hInvS hq⟩
  · intro s₀ hs₀ p hp
    change p ∈ support ((simulateQ chal
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).initP
        (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).tInit
        (RAMSnapshot.empty _) (wt.cIn.encode ()))).run (![qOut, cc], s₀)) at hp
    rw [hPhaseEq] at hp
    have hCI := phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ hXIb _ _ hh.dsInit hh.fitsInit)
      (implA J A) (answersIn_implA A)
    obtain ⟨q₀, hgsupp, hq₀_supp, _, hInvN0⟩ :=
      AutoSessRestCongr.phaseCoup_eval_support A Q chal₀ (fun _ bs => Inv bs.2) hAnsChal
        hCI hQi hs₀ hp
    have hInlInit : R_lift.init.eval (.cons () .nil) =
        (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f R.init)).eval (.cons () .nil) :=
      Comp.inlR_eval _ _
    rw [hInlInit] at hq₀_supp
    obtain ⟨hSimInit, hb0', hb1'⟩ := hLiftPhase R.init (.cons () .nil) ![qOut, cc] s₀ (q₀, p.2)
      (by dsimp only [i0] at hiqOut; simp; omega) (by dsimp only [i1] at hicc; simp; omega) hq₀_supp
    obtain ⟨hInvR0, hInvS1⟩ := hInvRInit s₀ hs₀ (q₀, p.2.2) hSimInit
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨hInvS1, by omega, by omega, q₀.2, hInvN0, hh.reachInit q₀ hgsupp, hInvR0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ p hp
    dsimp only [FsAdv1Code.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ chal
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).handleP
        (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).tStep snap (g.encQ t))).run bs) at hp
    rw [hPhaseEq] at hp
    have hCS := phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
      (phaseOKG_of_genOKC gS cd.rc.step hh.reqStep _ _ _
        (hXSb fuel' t snap sR hlt ht_in hInvN hRch) _ _
        (hh.dsStep fuel' t snap sR hlt ht_in hInvN hRch)
        (hh.fitsStep fuel' t snap sR hlt ht_in hInvN hRch))
      (implA J A) (answersIn_implA A)
    let ρS : Env [R.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    obtain ⟨⟨ans, sR'⟩, hgsupp, hqRaw, hDecEq, hInvN'⟩ :=
      AutoSessRestCongr.phaseCoup_eval_support A Q chal₀ (fun _ bs' => Inv bs'.2) hAnsChal
        hCS (hQs fuel' t sR hlt ht_in hRch) hInvS hp
    change g.decR t p.1.1 = Cd.rdec t ans at hDecEq
    change ((ans, sR'), p.2) ∈ support ((simulateQ chal₀ (R_lift.handle.eval ρS)).run bs) at hqRaw
    have hInlStep : R_lift.handle.eval ρS =
        (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f R.handle)).eval ρS :=
      Comp.inlR_eval _ _
    rw [hInlStep] at hqRaw
    have hmul0 : (fuel' + 1) * s0 = fuel' * s0 + s0 := Nat.succ_mul fuel' s0
    have hmul1 : (fuel' + 1) * s1 = fuel' * s1 + s1 := Nat.succ_mul fuel' s1
    obtain ⟨hSimStep, hb0', hb1'⟩ := hLiftPhase R.handle ρS bs.1 bs.2 ((ans, sR'), p.2)
      (by dsimp only [s0] at hmul0 hb0 ⊢; omega) (by dsimp only [s1] at hmul1 hb1 ⊢; omega) hqRaw
    dsimp only at hSimStep hb0' hb1'
    let sR'' : R.σ.denote := sR'
    have hImplSupp : ((Cd.rdec t ans, sR''), p.2.2) ∈
        support ((simulateQ impl ((R.impl (.inr t)).run sR)).run bs.2) := by
      have hEq : (simulateQ impl ((R.impl (.inr t)).run sR)).run bs.2 =
          (simulateQ impl (R.handle.eval ρS)).run bs.2 >>=
            fun q => pure ((Cd.rdec t q.1.1, q.1.2), q.2) := by
        change (simulateQ impl (R.handle.eval ρS >>= fun q => pure (Cd.rdec t q.1, q.2))).run bs.2 = _
        rw [simulateQ_bind, StateT.run_bind]
        simp only [simulateQ_pure, StateT.run_pure]
      rw [hEq, mem_support_bind_iff]
      exact ⟨((ans, sR''), p.2.2), hSimStep, by simp⟩
    obtain ⟨hWF_ans, hInvR', hInvS'⟩ :=
      hInvRStep fuel' hlt t ht_dsl sR bs.2 hInvR hInvS _ hImplSupp
    rw [hDecEq]
    exact ⟨hWF_ans, hInvS', by dsimp only [s0] at hmul0 hb0 ⊢; omega,
      by dsimp only [s1] at hmul1 hb1 ⊢; omega, sR'', hInvN',
      hh.reachStep fuel' sR hlt hRch t ht_in (ans, sR') hgsupp, hInvR'⟩

/-- Class-relativized wrapper around `RamAdv1CongrOK`. -/
@[expose] def RamAdv1CongrAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : OracleRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop,
    (∀ X, K_in X → AllGameQueries Q_in X) ∧
    RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram

/-- Class-relativized wrapper around `RamAdv2CongrOK`. -/
@[expose] def RamAdv2CongrAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    (w qF qOut cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop,
    (∀ X, K_in X → AllGameQueries Q_in X) ∧
    RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc R_ram

/-- Class-relativized wrapper around `RamCoin2CongrOK`. -/
@[expose] def RamCoin2CongrAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG : Type} (P : SessPrimArgs ℓ Pt)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (K_in : OracleComp (unifSpec + G) Bool → Prop) (g : GameWireCodec G)
    {In : Type} [BitCodec In]
    (w qF cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  ∃ Q_in : G.Domain → Prop,
    (∀ X, K_in X → AllGameQueries Q_in X) ∧
    ∀ x : In, RamCoin2CongrOK P WF_in Q_in g x w qF cc R_ram

/-- **9-reduction RAM congruence obligation bundle (`FsRamCongrHoles`)** for `compileFsRAMRedsR`. -/
structure FsRamCongrHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {idOf : Party → IdentityKey}
    (P : SessPrimArgs ℓ Pt) (WF : WFits Pt ℓ) (K : Classes Pt ℓ)
    (w : ℕ) (hw : 0 < w) (qR qep_maps : ℕ)
    (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf) : Prop where
  dflt_fs : ∀ t, WF.fs t default
  dflt_pub : ∀ t, WF.pub t default
  dflt_slot : ∀ t, WF.slot t default
  pubRed : RamAdv1CongrAt P (FsPubG Pt ℓ) WF.pub WF.fs K.fs (gameOf (FsG Pt ℓ))
    w qR qR (ratchetFsAdapterBudgetN qR qep_maps)
    (compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).pubRed
  prgRedZero : ∀ j < fsSlotCount qR,
    RamCoin2CongrAt (In := BitVec 256 × BitVec 256) P WF.pub K.pub (gameOf (FsPubG Pt ℓ))
      w qR (fsRatchetCostBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).prgRedZero (slotToHybridHopIndex qR j))
  multiRed : ∀ la : Bool,
    RamAdv2CongrAt P (SlotG Pt ℓ) WF.slot WF.pub K.pub (gameOf (FsPubG Pt ℓ))
      w qR qR (fsRatchetCostBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).multiRed la)
  slotSaltRed : ∀ j < fsSlotCount qR,
    RamAdv1CongrAt P (SlotG Pt ℓ) WF.slot WF.slot K.slot (gameOf (SlotG Pt ℓ))
      w qR qR (ratchetFsAdapterBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).slotSaltRed (slotToHybridHopIndex qR j))
  lSaltRed : RamAdv1CongrAt P SaltPrfG (fun _ _ => True) WF.slot K.slot (gameOf (SlotG Pt ℓ))
    w qR qR (ratchetFsAdapterBudgetN qR qep_maps)
    (compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).lSaltRed
  slotWireRed : ∀ j < fsSlotCount qR,
    RamAdv1CongrAt P (SlotG Pt ℓ) WF.slot WF.slot K.slot (gameOf (SlotG Pt ℓ))
      w qR qR (ratchetFsAdapterBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).slotWireRed (slotToHybridHopIndex qR j))
  lWireRed : RamAdv1CongrAt P (WireG ℓ) WF.wire WF.slot K.slot (gameOf (SlotG Pt ℓ))
    w qR qR (ratchetFsAdapterBudgetN qR qep_maps)
    (compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).lWireRed
  prgRedAuth : ∀ j < fsSlotCount qR,
    RamCoin2CongrAt (In := BitVec 256 × BitVec 256) P WF.pub K.pub (gameOf (FsPubG Pt ℓ))
      w qR (fsRatchetCostBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).prgRedAuth (slotToHybridHopIndex qR j))
  multiRedAuth : ∀ la : Bool,
    RamAdv2CongrAt P (SlotG Pt ℓ) WF.slot WF.pub K.pub (gameOf (FsPubG Pt ℓ))
      w qR qR (fsRatchetCostBudgetN qR qep_maps)
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).multiRedAuth la)

/-- **Deliverable B (`congr_fs_ram_of_holes`)**: `FsRamCongrHoles` produces `FsCongrW`. -/
theorem congr_fs_ram_of_holes {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {idOf : Party → IdentityKey}
    {P : SessPrimArgs ℓ Pt} {WF : WFits Pt ℓ} {K : Classes Pt ℓ}
    {w : ℕ} {hw : 0 < w} {qR qep_maps : ℕ}
    {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    {R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf}
    (h : FsRamCongrHoles P WF K w hw qR qep_maps cd R) :
    FsCongrW WF K qR ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).toMaps P w qR qep_maps) where
  pubRed := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.pubRed; ramAdv1CongrOK_advEqW hOK h.dflt_fs (hQ _ hX') hXX'
  prgRedZero j hj := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.prgRedZero j hj; ramCoin2CongrOK_prgEq hOK h.dflt_pub (hQ _ hX') hXX'
  multiRed la := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.multiRed la; ramAdv2CongrOK_advEqW hOK h.dflt_pub (hQ _ hX') hXX'
  slotSaltRed j hj := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.slotSaltRed j hj; ramAdv1CongrOK_advEqW hOK h.dflt_slot (hQ _ hX') hXX'
  lSaltRed := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.lSaltRed; advEqW_true_iff.mp (ramAdv1CongrOK_advEqW hOK h.dflt_slot (hQ _ hX') hXX')
  slotWireRed j hj := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.slotWireRed j hj; ramAdv1CongrOK_advEqW hOK h.dflt_slot (hQ _ hX') hXX'
  lWireRed := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.lWireRed; ramAdv1CongrOK_advEqW hOK h.dflt_slot (hQ _ hX') hXX'
  prgRedAuth j hj := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.prgRedAuth j hj; ramCoin2CongrOK_prgEq hOK h.dflt_pub (hQ _ hX') hXX'
  multiRedAuth la := fun hX' hXX' => let ⟨_, hQ, hOK⟩ := h.multiRedAuth la; ramAdv2CongrOK_advEqW hOK h.dflt_pub (hQ _ hX') hXX'

end RamCongrBridge

end Computational.Proofs.WordRAM.Session.FsCongrInst
