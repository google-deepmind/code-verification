/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness  -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge

/-!
# Tight Linear Native Transducer Linkers for Standalone PQXDH Lemma 1 (`PqMFTightLink`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`).
Drives `link1_ramProgramBits_le_tight` and `linkProg12_ramProgramBits_le_tight` with `TightCert1` /
`TightCert2` (`RawStats1` / `RawStats2`) certificates for all 3 `KeyInd` arms (`D_tight = 2 ^ 27`)
and all 7 `Auth` arms (`D_tight = 2 ^ 30`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightLink

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer
  RAMCfg RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer ansBudgetSum capQ₀
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits packBits
  ramComposeD ramInstrBits ramKindIO ramLinkFactor ramProgramBits ramQueryIOK ramRunHaltsAt ramTime
  ramTime0 ramTimeK ramWireMax restrictAnsAt routeUnifAssoc runnerIOK stepFuel supportAnsAt
  unifBridge wordsFor)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthAdversary AuthResponse BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr
  KemShCrAdv KeyIndAdversary KeyIndResponse MessageKeys PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv
  PrfHmacQuery PrfMsgKeys PrfMsgKeysAdv PrfMsgKeysQuery Primitives QueryBudget Setup SigQuery
  authSpec fitBytesRef_length gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp hmacSha256Ref
  isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery keyIndSpec prfCkExp prfHmacExp prfHmacSpec
  prfMsgKeysExp prfMsgKeysSpec primBaseImpl primImpl primQueryBudget primSpec sampleBytes32
  sampleMessageKeys80 sampleRandom64 sha256Ref sigAndDdhSpec sigOracleSpec word128ToBytes
  word256ToBytes)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecAuthQuery instBitCodecAuthResponse
  instBitCodecKeyIndQuery instBitCodecKeyIndResponse instBitCodecPrfHmacQuery
  instBitCodecPrfMsgKeysQuery instBitCodecPrimQuery instBitCodecSigQuery)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind keyIndKindCounts keyIndQueryKind
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf gdhWire
  intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire
  sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin
  GapSigNativeRAMWithin KemShCrNativeRAMWithin PrfCkNativeRAMWithin PrfHmacNativeRAMWithin
  PrfMsgKeysNativeRAMWithin SpqrOutBounded authWireMin instBitCodecAuthSigma
  instBitCodecKeyIndSigma pqxdhAddrBudget pqxdhDescH pqxdhTimeH prfHmacAnsBudget
  prfMsgKeysAnsBudget primAnsBudget ramWireMin sigAndDdhAnsBudget)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum chainKdf_byte_lens
  encode_bool_len encode_bytes_len encode_msgKeys_len_le primImpl_shortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 RawStats2
  link1_ramProgramBits_le_tight linkProg12_ramProgramBits_le_tight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery lawful_bytes
  lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (ExtGameAdvRAM twoStageTimeH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CkInHonest CpaIn₂Honest GdhInHonest IntAnsHonest KeyIndAdvOK MkAnsHonest PrimAnsHonest
  RAMHandleLoopHaltsByKind RAMHandleLoopHonestResp RAMRed2ForAbstract RAMRedForAbstract
  ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnitInHonest
  authBoundedAdv_advGameBounded authNIO cpaChOK gdhChalPreds intChalPreds isGameKind
  isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO liftChalPred mkChalPreds
  pqChalAnsBudget pqPrimAnsBudget primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt clsPredOne clsPredThreeRightSum clsPredTwoSum linkRegs modeCapTotal
  modeNumClasses modeSpec_one modeSpec_threeRightSum modeSpec_twoSum packBits_mem_lt
  ramInstrBits_ge_six wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom
  capQ_simulateQ_routeUnifAssoc ckPair_honest_and_fit deriveMsgKeys_exact_lens
  isQueryBoundP_routeUnifAssoc pqChalAnsBudget_eq_prfHmac pqChalAnsBudget_eq_prfMsgKeys
  pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem
  sampleBytes32_len shortAnsNonemptyAt_prfHmac shortAnsNonemptyAt_prfMsgKeys
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh
  shortAnsNonemptyAt_sum sigPkGen_honest_and_fit simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_stateful_eq_of_honest
  simulateQ_unifBridge_toQueryImpl unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (Link2ExecSound clampCpa_eq_self
  evalRAMPhase_supportAnsAt_of_halts linkChooseW linkChooseWCpa linkFindW mkCpaNat
  mkCpaNat_bounded mkCpaNat_support_choose mkPrimLink2Params mkShcrNat mkShcrNat_bounded
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  constWordFallbackCode constWordFallback_spec restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (Link2Params linkProg1 linkProg2)

/-! ## §1. Bundled Tight Certificates & Shared Game Context -/

/-- Bundled tight 1-stage `RawStats1` + relocation/size budget certificate at `D_tight`. -/
def TightCert1 (D_tight : ℕ) (R : OracleRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt,
    RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R ∧
    15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧ K_pc ≤ 47 ∧
    2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 204 < 2 ^ K_pc ∧
    max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc + 2)) * (L1 + L2 + L3) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc + 2)) * Q_cnt +
      (140 + 2 * (2 * K_pc + 2)) * H_cnt ≤ D_tight

theorem TightCert1.of_raw {D_tight N₀ nfbN₀ K_pc L1 L2 L3 W_sum Q_cnt H_cnt : ℕ}
    {R : OracleRAMTransducer} (hRaw : RawStats1 N₀ L1 L2 L3 W_sum Q_cnt H_cnt 0 R)
    (hnfb : natFieldBits N₀ ≤ nfbN₀) (hN₀ : 15 ≤ N₀ := by decide) (hK : K_pc ≤ 47 := by decide)
    (hReloc : 2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 204 < 2 ^ K_pc := by decide)
    (hDTight : max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc + 2)) * (L1 + L2 + L3) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc + 2)) * Q_cnt +
      (140 + 2 * (2 * K_pc + 2)) * H_cnt ≤ D_tight := by decide) :
    TightCert1 D_tight R :=
  ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩

/-- Bundled tight 2-stage `RawStats2` + relocation/size budget certificate at `D_tight`. -/
def TightCert2 (D_tight : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∃ N₀ nfbN₀ K_pc1 K_pc2 L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2,
    RawStats2 N₀ L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R ∧
    15 ≤ N₀ ∧ natFieldBits N₀ ≤ nfbN₀ ∧ K_pc1 ≤ 47 ∧ K_pc2 ≤ 47 ∧
    2 * (L1 + L2 + L3) + 32 * Q1 + 3 * H1 + 400 < 2 ^ K_pc1 ∧
    2 * (L4 + L5 + L6) + 32 * Q2 + 3 * H2 + 400 < 2 ^ K_pc2 ∧
    max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc1 + 2)) * (L1 + L2 + L3) +
      max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc2 + 2)) * (L4 + L5 + L6) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc1 + 2)) * Q1 +
      (1500 + 2 * 192 + 15 * (2 * K_pc2 + 2)) * Q2 +
      (140 + 2 * (2 * K_pc1 + 2)) * H1 + (140 + 2 * (2 * K_pc2 + 2)) * H2 ≤ D_tight

theorem TightCert2.of_raw
    {D_tight N₀ nfbN₀ K_pc1 K_pc2 L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 : ℕ}
    {R : TwoStageRAMTransducer}
    (hRaw : RawStats2 N₀ L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R)
    (hnfb : natFieldBits N₀ ≤ nfbN₀) (hN₀ : 15 ≤ N₀ := by decide)
    (hK1 : K_pc1 ≤ 47 := by decide) (hK2 : K_pc2 ≤ 47 := by decide)
    (hS1 : 2 * (L1 + L2 + L3) + 32 * Q1 + 3 * H1 + 400 < 2 ^ K_pc1 := by decide)
    (hS2 : 2 * (L4 + L5 + L6) + 32 * Q2 + 3 * H2 + 400 < 2 ^ K_pc2 := by decide)
    (hDTight :
      max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc1 + 2)) * (L1 + L2 + L3) +
      max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc2 + 2)) * (L4 + L5 + L6) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * K_pc1 + 2)) * Q1 +
      (1500 + 2 * 192 + 15 * (2 * K_pc2 + 2)) * Q2 +
      (140 + 2 * (2 * K_pc1 + 2)) * H1 + (140 + 2 * (2 * K_pc2 + 2)) * H2 ≤ D_tight := by decide) :
    TightCert2 D_tight R :=
  ⟨N₀, nfbN₀, K_pc1, K_pc2, L1, L2, L3, L4, L5, L6, W_sum, Q1, Q2, H1, H2,
    hRaw, hN₀, hnfb, hK1, hK2, hS1, hS2, hDTight⟩

/-- Shared game, wire, and resource context for all 1-stage & 2-stage tight linkers. -/
structure LinkGameCtx {ιG : Type} (G : OracleSpec ιG) [BitCodec G.Domain]
    [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    (S : Setup) (P : Primitives) (b : QueryBudget) (w n nIO q_off T_A D_A : ℕ)
    (counts : Fin 2 → ℕ) (g_game : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (advOK : OracleComp (unifSpec + G) Bool → Prop) : Prop where
  hP : CryptoWellFormedPrimitivesδ P
  hSpqr : SpqrOutBounded P
  hLawG : LawfulBitCodec G.Domain
  hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length
  hSigG : ∀ (gq : G.Domain) (a : G.Range gq),
    BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ BitCodec.encode a
  hDefaultG : ∃ dAnsBits : List Bool, dAnsBits.length ≤ 8 ∧
    ∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t, dAnsBits = BitCodec.encode (ans₀ t)
  hGameEnc : g_game.encQ = BitCodec.encode
  hGameKindLt : ∀ t : G.Domain, g_game.kind t < 2
  hw : RAMWordWindow w
  hnMin : ramWireMin ≤ n
  hnMax : n ≤ ramWireMax
  hnIO_lo : n + 2 ^ 18 ≤ nIO
  hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20)
  hqOff : q_off ≤ b.q_ro + b.q_roRoot
  hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO
  hDA : Fits w D_A
  hCountsLe : counts 0 ≤ b.q_total ∧ counts 1 ≤ b.q_total
  hAdv : ExtGameAdvRAM G w n T_A b.q_total D_A oa
  hAdvBnd : AdvGameBounded g_game b.q_total counts n oa
  hAdvOK : advOK oa
  hAdvMono : ∀ oa' : OracleComp (unifSpec + G) Bool,
    (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
      oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa'

theorem mkKeyIndCtx {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hn : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n)) (hDA : Fits w D_A)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run) :
    LinkGameCtx (keyIndSpec S) S P b w n (keyIndNIO n) b.q_ro T_A D_A (keyIndKindCounts b)
      (keyIndGame S) A.1.run (KeyIndAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_keyIndQuery S,
    hEncPos := fun t => by cases t <;> (simp only [BitCodec.encode, enc, List.length_append, List.length_cons, List.length_nil]; omega),
    hSigG := fun _ _ => rfl,
    hDefaultG := ⟨BitCodec.encode KeyIndResponse.noneResp, by simp [BitCodec.encode, enc, natToBits],
      fun _ => KeyIndResponse.noneResp, fun _ => rfl⟩,
    hGameEnc := rfl, hGameKindLt := fun t => (keyIndQueryKind t).isLt, hw, hnMin := hn, hnMax,
    hnIO_lo := le_rfl, hnIO_hi := Nat.le_max_left _ _, hqOff := Nat.le_add_right b.q_ro b.q_roRoot,
    hOK, hDA,
    hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := keyIndBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2,
    hAdvMono := fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1,
      hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2⟩ }

theorem mkAuthCtx {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n T_A D_A : ℕ}
    (hw : RAMWordWindow w) (hn : authWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (authNIO n)) (authNIO n)) (hDA : Fits w D_A)
    (A : BoundedAdv (AuthAdversary S) b)
    (hA : ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run) :
    LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A (authKindCounts b)
      (authGame S) A.1.run (AuthAdvOK S b) :=
  { hP, hSpqr, hLawG := lawful_authQuery S,
    hEncPos := fun t => by cases t <;> (simp only [BitCodec.encode, enc, List.length_append, List.length_cons, List.length_nil]; omega),
    hSigG := fun _ _ => rfl,
    hDefaultG := ⟨BitCodec.encode AuthResponse.noneResp, by simp [BitCodec.encode, enc, natToBits],
      fun _ => AuthResponse.noneResp, fun _ => rfl⟩,
    hGameEnc := rfl, hGameKindLt := fun t => (authQueryKind t).isLt, hw,
    hnMin := by unfold ramWireMin; unfold authWireMin at hn; omega, hnMax,
    hnIO_lo := Nat.le_max_left _ _, hnIO_hi := le_rfl, hqOff := le_rfl, hOK, hDA,
    hCountsLe := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩,
    hAdv := hA, hAdvBnd := authBoundedAdv_advGameBounded A hA.2, hAdvOK := A.2,
    hAdvMono := fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1,
      hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2.1, hM _ _ A.2.2.2.2.2.2⟩ }

/-! ## §2. Local Arithmetic & Tight Single-Stage Core (`pqxdhLink1_core_tight`) -/

private theorem p_length_lt_pow_of_bits_local {r_A w D_A : ℕ} (p_A : RAMProgram r_A)
    (hDA : Fits w D_A) (hBits : ramProgramBits p_A ≤ D_A) : p_A.length < 2 ^ w := by
  have hSum : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons hd tl ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := hSum p_A; unfold Fits at hDA; unfold ramProgramBits at hBits; omega

private theorem max_cInstr_mono {a b c : ℕ} (h : a ≤ b) :
    max (max 76 (18 + a)) c ≤ max (max 76 (18 + b)) c :=
  Nat.max_le.2 ⟨Nat.le_trans (Nat.max_le.2 ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_left h 18) (Nat.le_max_right _ _)⟩) (Nat.le_max_left _ _),
    Nat.le_max_right _ _⟩

private theorem ramWidthOK_mul_lt {w A nIO : ℕ} (hOK : RAMWidthOK w A nIO) :
    (A + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hOK
  by_cases h0 : (A + nIO + 1) * (w + 1) = 0
  · have := Nat.two_pow_pos w; omega
  · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)

private theorem pqxdhLink1_time_le_local
    {qTot n nIO w wordsIn T_A T_unif T_split qInit qFin qk0 qk1 c0 c1 tInit tStep tFin sk0 sk1
      rtU rtS : ℕ}
    (hw192 : w ≤ 192) (hWordsIn : wordsIn ≤ n) (hnIO_lo : n + 2 ^ 18 ≤ nIO)
    (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) (hrtU_ge : 1024 ≤ rtU) (hrtS_ge : 1024 ≤ rtS)
    (hTu : 2 * T_unif + 16 * (qInit + qTot * max qk0 qk1 + qFin) + 64 ≤ rtU)
    (hTs : 2 * T_split + 16 * (qInit + c0 * qk0 + c1 * qk1 + qFin) + 64 ≤ rtS)
    (hTimeUnif : tInit + qTot * tStep + tFin ≤ T_unif)
    (hKindSum : tInit + (c0 * sk0 + c1 * sk1) + tFin ≤ T_split)
    (P_cmp : Prop) [Decidable P_cmp] :
    (10 * (1 + wordsIn) + 22) + (2 * tInit + 16 * qInit + 3) + 1 + T_A +
      qTot * (63 * n + 21 * n + 2 * w + 91) +
      2 * (if P_cmp then c0 * tStep + c1 * tStep else c0 * sk0 + c1 * sk1) +
      16 * (c0 * qk0 + c1 * qk1) +
      9 + (2 * tFin + 16 * qFin + 3) + (18 + (min T_unif T_split + nIO + 2)) ≤
      T_A + 4 * (if P_cmp then rtU else rtS) + 1024 * ((qTot + 1) * (nIO + 1)) := by
  have hPerQ : qTot * (63 * n + 21 * n + 2 * w + 91) ≤ 85 * ((qTot + 1) * (nIO + 1)) :=
    (Nat.mul_le_mul_left qTot (show 63 * n + 21 * n + 2 * w + 91 ≤ 85 * (nIO + 1) by omega)).trans <| by
      rw [show qTot * (85 * (nIO + 1)) = 85 * (qTot * (nIO + 1)) by ring]
      exact Nat.mul_le_mul_left 85 (Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot))
  have h1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hIOGe : 2 ^ 18 + 1 ≤ (qTot + 1) * (nIO + 1) := by omega
  split_ifs with hCmp
  · have := Nat.min_le_left T_unif T_split
    have := Nat.mul_le_mul_right tStep hc0; have := Nat.mul_le_mul_right tStep hc1
    have := Nat.mul_le_mul hc0 (Nat.le_max_left qk0 qk1)
    have := Nat.mul_le_mul hc1 (Nat.le_max_right qk0 qk1); omega
  · have := Nat.min_le_right T_unif T_split; omega

private theorem link1_desc_le_tight_R {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] {Out : Type} [BitCodec Out] {r_A : ℕ}
    (R : OracleRAMTransducer) (P_lk : Link1Params R.r r_A) (dOut : Out)
    (hPI : P_lk.p_init = R.initP) (hPH : P_lk.p_handle = R.handleP) (hPF : P_lk.p_fin = R.finishP)
    {D_tight D_A : ℕ} (hCert : TightCert1 D_tight R)
    (hFbSpec : FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode)
    (hw192 : P_lk.w ≤ 192) (hFbLen : P_lk.fallbackLen = 4)
    (hDA : Fits P_lk.w D_A) (hBitsA : ramProgramBits P_lk.p_A ≤ D_A)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8)
    (hConsts : P_lk.bankBase < 2 ^ 192 ∧ P_lk.bankSize < 2 ^ 192 ∧ P_lk.stageBase < 2 ^ 192 ∧
      P_lk.dfltBase < 2 ^ 192 ∧ P_lk.abortOutBase < 2 ^ 192 ∧ P_lk.abortOutLen < 2 ^ 192 ∧
      P_lk.abortWordVal < 2 ^ 192 ∧ P_lk.initWords < 2 ^ 192) :
    ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A := by
  obtain ⟨N₀, nfbN₀, K_pc, L1, L2, L3, W_sum, Q_cnt, H_cnt, hRaw, hN₀, hnfb, hK, hReloc, hDTight⟩ := hCert
  have hRr : R.r = numRegs := hRaw.r_eq
  cases R with
  | mk r_R initP handleP finishP tInit tStep tStepK tFin =>
    dsimp only at hRr hPI hPH hPF hRaw; subst hRr; rw [← hPI, ← hPH, ← hPF] at hRaw
    have hABits192 : ramProgramBits P_lk.p_A < 2 ^ 192 :=
      lt_of_le_of_lt hBitsA (lt_of_lt_of_le hDA (Nat.pow_le_pow_right (by decide) hw192))
    have hL1 := hRaw.len1_le; have hL2 := hRaw.len2_le; have hL3 := hRaw.len3_le
    have hW := hRaw.wide_le; have hQ := hRaw.qrys_le; have hH := hRaw.hlts_le; have hM := hRaw.macs_le
    dsimp only at hL1 hL2 hL3 hW hQ hH hM
    have hProgBits := link1_ramProgramBits_le_tight P_lk (G := G) hFbSpec N₀ K_pc hN₀ hK hw192
      (by rw [hFbLen]; decide) hABits192 hConsts (by rw [hFbLen]; omega)
    have hM1 := Nat.mul_le_mul (max_cInstr_mono hnfb (c := 33 + (2 * K_pc + 2)))
      (show P_lk.p_init.length + P_lk.p_handle.length + P_lk.p_fin.length ≤ L1 + L2 + L3 by omega)
    have hM2 := Nat.mul_le_mul
      (show 1500 + 2 * P_lk.w + 15 * (2 * K_pc + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc + 2) by omega) hQ
    have hM3 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc + 2)) hH
    have hM4 : (60 + natFieldBits N₀) * (PqMFTightReloc.countMacro P_lk.p_init +
        PqMFTightReloc.countMacro P_lk.p_handle + PqMFTightReloc.countMacro P_lk.p_fin) = 0 := by
      rw [Nat.eq_zero_of_le_zero hM, Nat.mul_zero]
    have hBA : 516 * ramProgramBits P_lk.p_A ≤ ramLinkFactor * D_A := by
      unfold ramLinkFactor; exact Nat.mul_le_mul (by decide) hBitsA
    have hCst : 70000 + (BitCodec.encode dOut).length ≤ ramComposeD := by unfold ramComposeD; omega
    unfold pqxdhDescH; clear hABits192 hConsts hReloc hDA hFbSpec hFbLen hN₀ hnfb hK hw192; omega

set_option maxHeartbeats 400000 in
/-- **Tight linear unified 1-stage PQXDH native linker (`pqxdhLink1_core_tight`).** -/
private theorem pqxdhLink1_core_tight {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {T : OracleSpec ιT} {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
    {w n n_in nIO q_off T_A D_A Q_L : ℕ} {counts : Fin 2 → ℕ}
    {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    {ansW_raw ansW_halt : W.Domain → ℕ}
    {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {chalPreds : Fin numClasses → W.Domain → Bool} {chalCaps : Fin numClasses → ℕ}
    {mode : CapMode} {clsPred : Fin 4 → W.Domain → Bool} {linkCaps : Fin 4 → ℕ}
    (ctx : LinkGameCtx G S P b w n nIO q_off T_A D_A counts g_game oa advOK)
    (dOut : Out) (ws : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer)
    (hCert : TightCert1 D_tight R) (hnIn : n_in ≤ ramWireMin)
    (hdOutLen : (BitCodec.encode dOut).length ≤ 8) (hLawOut : LawfulBitCodec Out)
    (hWireIn : ws.cIn.encode = BitCodec.encode) (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut) (hWireOutDec : ws.cOut.decode = BitCodec.decode)
    (hGameEq : ws.game = g_game)
    (hAnsEq : ansW_raw = ansW_halt) (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : mode ≠ .uncapped) (hMode : ModeSpec mode W w clsPred)
    (hCapMap : ∀ j : Fin 4, j.val < modeNumClasses mode →
      ∃ i : Fin numClasses, (∀ q, clsPred j q = chalPreds i q) ∧ linkCaps j = chalCaps i)
    (hQL : modeCapTotal mode linkCaps ≤ Q_L)
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts ansW_raw honestIn honestW
      chalPreds chalCaps ws R advOK) :
    ∃ g : In → OracleComp (unifSpec + W) Out,
      TargetRAMWithin W w n_in ansW_halt (pqxdhTimeH S b q_off T_A nIO) Q_L
        (pqxdhDescH D_tight D_A) g ∧
      (∀ (x : In) (j : Fin 4), j.val < modeNumClasses mode →
        IsQueryBoundP (g x) (fun t => liftPred (clsPred j) t = true) (linkCaps j)) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ n_in → honestIn x →
        simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a)) (g x) =
          simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a))
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) ∧
      (∀ (x : In) (impl : QueryImpl W ProbComp),
        (BitCodec.encode x).length ≤ n_in → honestIn x →
        (∀ q a, a ∈ support (impl q) → honestW q a ∧ ShortAnsAt W ansW_halt q a) →
        simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (g x) =
          simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total)) := by
  subst hAnsEq
  obtain ⟨dAnsBits, hdAnsLen, ans₀, hAns₀⟩ := ctx.hDefaultG
  have hDefaultG : ∀ gq : G.Domain, ∃ dAns : G.Range gq,
      BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits :=
    fun gq => ⟨ans₀ gq, by rw [ctx.hSigG, hAns₀]⟩
  have hGameEnc : ws.game.encQ = BitCodec.encode := hGameEq ▸ ctx.hGameEnc
  have hGameKindLt : ∀ t : G.Domain, ws.game.kind t < 2 := hGameEq ▸ ctx.hGameKindLt
  have hAdvBnd : AdvGameBounded ws.game b.q_total counts n oa := hGameEq ▸ ctx.hAdvBnd
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hBitsA, hRunA0⟩, hFitA⟩ := ctx.hAdv
  obtain ⟨hRunA_H, hRunA_C, hRunA_Eq⟩ := hRunA0 () (by decide)
  obtain ⟨T_unif, T_split, qInit, qFin, qKind,
    hTu, hTs, _, hTimeUnif, ⟨htStepKLen, hKindSum⟩, hChainH⟩ := hRed.res.budgetAndChain
  obtain ⟨hw64, hw192⟩ := ctx.hw
  let bankSz := min T_unif T_split + nIO + 2
  let stageB := 2 ^ (w - 4) + bankSz
  let dfltB := stageB + max 1 (wordsFor w n)
  let abortB := dfltB + 1
  let P_lk : Link1Params R.r r_A :=
    { w := w, n_in := n_in, n := n, nAns_A := n, n_q := 2 ^ w - 1, mode := mode, caps := linkCaps,
      addrBound := 2 ^ (w - 4), bankBase := 2 ^ (w - 4), bankSize := bankSz, stageBase := stageB,
      dfltBase := dfltB, dfltWords := 1, abortOutBase := abortB,
      abortOutLen := (BitCodec.encode dOut).length,
      abortWordVal := (packBits w (BitCodec.encode dOut)).headD 0,
      p_init := R.initP, p_handle := R.handleP, p_fin := R.finishP, p_A := p_A,
      fallbackLen := 4, fallbackSteps := 4, fallbackCode := constWordFallbackCode w dfltB dAnsBits }
  let T_H := pqxdhTimeH S b q_off T_A nIO
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hPowW192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPowSplit : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hEq : w = (w - 4) + 4 := by omega
    conv_rhs => rw [hEq, Nat.pow_add]
    ring
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW_lt := ramWidthOK_mul_lt ctx.hOK
  have hAddrLtBank : pqxdhAddrBudget S b T_A nIO < 2 ^ (w - 4) := by
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by nlinarith
    omega
  have hnMinVal : ramWireMin = 2 ^ 16 := rfl; have hnMaxVal : ramWireMax = 2 ^ 20 := rfl
  have hBankLt : bankSz < 2 ^ (w - 4) := lt_of_le_of_lt (by
    have hRamMin : min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) ≤
        pqxdhAddrBudget S b T_A nIO :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
        S b ctx.hqOff T_A nIO
    have hMinT : 2 * min T_unif T_split + 64 ≤
        min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) := by
      clear hCert hPowW192 hPow64 hPow60; omega
    have hIO_le_addr : 1024 * (nIO + 1) ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      clear hCert hPowW192 hPow64 hPow60; omega
    dsimp only [bankSz]; clear hCert hPowW192 hPow64 hPow60; omega) hAddrLtBank
  have hTH_fit : T_H ≤ 2 ^ w := le_of_lt <| lt_of_le_of_lt
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget
      S b ctx.hqOff T_A nIO)
    (lt_of_lt_of_le hAddrLtBank (by omega))
  have hWF_nin := wordsFor_le_self w n_in; have hWF_n := wordsFor_le_self w n
  have hLay : P_lk.LayoutOK dOut :=
    { w_ge := Nat.le_trans (by decide) hw64
      n_in_fit := lt_of_le_of_lt hnIn (lt_of_lt_of_le (by rw [hnMinVal]; decide) hPow64)
      n_fit := lt_of_le_of_lt ctx.hnMax (lt_of_lt_of_le (by rw [hnMaxVal]; decide) hPow64)
      nAns_fit := lt_of_le_of_lt (Nat.add_le_add ctx.hnMax ctx.hnMax)
        (lt_of_lt_of_le (by rw [hnMaxVal]; decide) hPow64)
      n_q_fit := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
      p_A_fit := p_length_lt_pow_of_bits_local p_A ctx.hDA (by omega)
      bank_ge_two := by dsimp [P_lk, bankSz]; exact Nat.le_add_left 2 _
      initWords_le_addr := le_trans (show 1 + wordsFor w n_in ≤ 1 + 2 ^ 16 by rw [hnMinVal] at hnIn; omega)
        (le_trans (by decide) hPow60)
      initWords_le_bank := by
        dsimp [P_lk, Link1Params.initWords, bankSz]
        have : 1 + wordsFor w n_in ≤ nIO + 2 := by
          have h1 := ctx.hnMin; have h2 := ctx.hnIO_lo; rw [hnMinVal] at hnIn h1; omega
        exact le_trans this (Nat.add_le_add_right (Nat.le_add_left nIO _) 2)
      qWords_le_bank := le_trans (show 1 + wordsFor w n ≤ nIO + 2 by have := ctx.hnIO_lo; omega)
        (Nat.add_le_add_right (Nat.le_add_left nIO _) 2)
      addr_le_bank := le_rfl, bank_le_stage := le_rfl, stage_le_dflt := le_rfl, dflt_le_abort := le_rfl
      total_lt_pow := by
        dsimp [P_lk, Link1Params.totalAddrBound, abortB, dfltB, stageB]
        have : max 1 (wordsFor w n) ≤ n + 1 := Nat.max_le.2 ⟨by omega, by omega⟩
        have : n ≤ 2 ^ 20 := ctx.hnMax
        clear hCert hPowW192 hPow64 hW_lt; omega
      dOut_len_le_w := le_trans hdOutLen (le_trans (by decide) hw64)
      abortOutLen_eq := rfl, abortWordVal_eq := rfl }
  have hFbSpec : FallbackSpec G P_lk.w P_lk.nAns_A P_lk.stageBase P_lk.dfltBase P_lk.dfltWords
      P_lk.fallbackLen P_lk.fallbackSteps P_lk.fallbackCode :=
    constWordFallback_spec G w n stageB dfltB dAnsBits (by omega)
      (le_trans hdAnsLen (le_trans (by decide) hw64))
      (by have := ctx.hnMin; rw [hnMinVal] at this; omega) hDefaultG
  have hDL : ramProgramBits P_lk.prog + (BitCodec.encode dOut).length ≤ pqxdhDescH D_tight D_A := by
    have hTot192 : P_lk.totalAddrBound < 2 ^ 192 := lt_of_lt_of_le hLay.total_lt_pow hPowW192
    have hAbWordLt : P_lk.abortWordVal < 2 ^ 192 := by
      dsimp only [P_lk]; rcases hpk : packBits w (BitCodec.encode dOut) with _ | ⟨v, tl⟩
      · simp
      · exact lt_of_lt_of_le (packBits_mem_lt (BitCodec.encode dOut) (by rw [hpk]; simp)) hPowW192
    have hT : P_lk.bankBase ≤ P_lk.totalAddrBound ∧ P_lk.bankSize ≤ P_lk.totalAddrBound ∧
        P_lk.stageBase ≤ P_lk.totalAddrBound ∧ P_lk.dfltBase ≤ P_lk.totalAddrBound ∧
        P_lk.abortOutBase ≤ P_lk.totalAddrBound := by
      dsimp only [P_lk, Link1Params.totalAddrBound, abortB, dfltB, stageB]; omega
    exact link1_desc_le_tight_R R P_lk dOut rfl rfl rfl hCert (G := G) hFbSpec hw192 rfl
      ctx.hDA (le_trans (Nat.le_add_right _ _) hBitsA) hdOutLen
      ⟨lt_of_le_of_lt hT.1 hTot192, lt_of_le_of_lt hT.2.1 hTot192, lt_of_le_of_lt hT.2.2.1 hTot192,
       lt_of_le_of_lt hT.2.2.2.1 hTot192, lt_of_le_of_lt hT.2.2.2.2 hTot192,
       lt_of_le_of_lt hdOutLen (by decide), hAbWordLt,
       lt_of_le_of_lt (Nat.add_le_add_left (le_trans hWF_nin hnIn) 1) (by rw [hnMinVal]; decide)⟩
  clear hCert hPowW192 hPow64 hPow60
  let kindOf : G.Domain → Fin 2 := fun gq => ⟨ws.game.kind gq, hGameKindLt gq⟩
  let stepMax : Fin 2 → ℕ :=
    if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then fun _ => R.tStep
    else fun k => R.tStepK.getD k.val 0 + ramKindIO w n
  have hKindBnd : ∀ k : Fin 2,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k) :=
    fun k => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t
      · simp [liftPred] at hq
      · simp only [liftPred, decide_eq_true_eq, Fin.ext_iff, kindOf] at hq; simp [isGameKind, hq])
      (hAdvBnd.2.1 k)
  have hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P_lk.n →
      stepFuel P_lk.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq) := by
    intro gq hLen; dsimp only [P_lk, stepMax]; unfold stepFuel
    split_ifs
    · rcases R.tStepK with _ | ⟨_, _⟩ <;> [exact le_rfl; exact Nat.min_le_left _ _]
    · rcases hKeq : R.tStepK with _ | ⟨hd, tl⟩
      · rw [hKeq] at htStepKLen; simp at htStepKLen
      · refine le_trans (Nat.min_le_right _ _) ?_
        have hLtLen : ws.game.kind gq < (hd :: tl).length := by rw [← hKeq, htStepKLen]; exact hGameKindLt gq
        have hGetD : (hd :: tl).getD (ws.game.kind gq) R.tStep = (hd :: tl).getD (kindOf gq).val 0 := by
          dsimp only [kindOf]; simp [List.getD, List.getElem?_eq_getElem hLtLen]
        have hMulLe : runnerIOK * ((ws.game.encQ gq).length / w + 1) ≤ ramKindIO w n := by
          unfold ramKindIO; rw [hGameEnc]
          exact Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hLen) 1)
        dsimp only; rw [hGetD]; exact Nat.add_le_add_left hMulLe _
  have hTL : (10 * P_lk.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      b.q_total * P_lk.perQueryLinkSteps + 2 * (∑ k : Fin 2, counts k * stepMax k) +
      16 * (∑ k : Fin 2, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P_lk.bankSize) ≤ T_H := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hKindSum
    have hStepSumEq : counts 0 * stepMax 0 + counts 1 * stepMax 1 =
        if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
          counts 0 * R.tStep + counts 1 * R.tStep
        else counts 0 * (R.tStepK.getD 0 0 + ramKindIO w n) +
          counts 1 * (R.tStepK.getD 1 0 + ramKindIO w n) := by dsimp only [stepMax]; split_ifs <;> rfl
    have hTH_ge : T_A + 4 * (if stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off then
        pqxdhRAMTime S b nIO else pqxdhRAMTimeSplit S b q_off nIO) +
        1024 * ((b.q_total + 1) * (nIO + 1)) ≤ T_H := by
      dsimp only [T_H]; unfold pqxdhTimeH pqxdhRAMTime pqxdhRAMTimeSplit linkOverhead; dsimp only
      split_ifs with hC
      · rw [Nat.min_eq_left hC]; exact Nat.le_add_right _ _
      · rw [Nat.min_eq_right (Nat.le_of_not_le hC)]; exact Nat.le_add_right _ _
    have hRTU_ge : 1024 ≤ pqxdhRAMTime S b nIO := by
      clear * -; unfold pqxdhRAMTime ramTime ramTime0; omega
    have hRTS_ge : 1024 ≤ pqxdhRAMTimeSplit S b q_off nIO := by
      clear * -; unfold pqxdhRAMTimeSplit ramTime ramTime0; omega
    dsimp only [P_lk, Link1Params.perQueryLinkSteps, Link1Params.initWords, bankSz]; rw [hStepSumEq]
    exact le_trans (pqxdhLink1_time_le_local hw192 (by have := ctx.hnMin; omega) ctx.hnIO_lo
      ctx.hCountsLe.1 ctx.hCountsLe.2 hRTU_ge hRTS_ge hTu hTs hTimeUnif hKindSum
      (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)) hTH_ge
  let Inv_loop := RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n bankSz ansW_raw
  let Inv_honest := RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n honestW
  have hInitH : ∀ x : In, (BitCodec.encode x).length ≤ P_lk.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ Inv_loop b.q_total counts ⟨c.data, c.touched⟩ := by
    intro x hx o ho
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, _, hLoop⟩ :=
      hChainH x (by rw [hWireIn]; dsimp [P_lk] at hx; have := ctx.hnMin; have := ctx.hnIO_lo; omega) o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, hLoop⟩
  have hStepH : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P_lk.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.handleP
            (stepFuel P_lk.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P_lk.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P_lk.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩ := by
    intro qRem' rem snap gq hInv hRem hLen o ho
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, hCanon, hLoop'⟩ :=
      hInv.2 gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) o ho
    exact ⟨out, c, rfl, ht, hq, hTouch, by rw [ctx.hSigG]; exact congrArg _ hCanon, hLoop'⟩
  have hFinH : ∀ (qRem : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_raw
          (MainSecurity.ramRunPhase (spec := W) P_lk.w RAMMacros.none R.finishP R.tFin snap
            (BitCodec.encode bOut)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P_lk.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
    intro qRem rem snap bOut hInv o ho
    have hbLen : (ws.cAOut.encode bOut).length ≤ n := by
      rw [hWireAOut, encode_bool_len]; have := ctx.hnMin; rw [hnMinVal] at this; omega
    have hFinPhase := match qRem, hInv with | 0, h => h bOut hbLen | _ + 1, h => h.1 bOut hbLen
    rw [hWireAOut] at hFinPhase
    obtain ⟨out, c, rfl, ht, hq, _, hTouch, y, tail, hDec⟩ := hFinPhase o ho
    rw [hWireOutDec] at hDec; exact ⟨out, c, rfl, ht, hq, hTouch, y, tail, hDec⟩
  have hUnbSup : ∀ {α : Type} (oa' : OracleComp (unifSpec + W) α),
      Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest honestW oa' =
        supportHonest honestW oa' := fun oa' => by
    unfold Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.supportHonest supportHonest; congr 2
  have hInitHonest : ∀ x : In, honestIn x →
      ∀ p₀ ∈ supportHonest honestW (evalRAMPhase (spec := W) P_lk.w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)), Inv_honest b.q_total counts p₀.2 :=
    fun x hHx p₀ hp₀ => hRed.res.honestResp x hHx p₀ (hUnbSup _ ▸ hp₀)
  have hStepHonest : ∀ (qRem' : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P_lk.n →
      ∀ p ∈ supportHonest honestW (evalRAMPhase (spec := W) P_lk.w RAMMacros.none R.handleP
            (stepFuel P_lk.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ P_lk.nAns_A ∧
        Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2 := by
    intro qRem' rem snap gq hInv hRem hLen p hp
    obtain ⟨hCanon, hLenLe, hNext⟩ := hInv gq (kindOf gq) rfl hRem (by rwa [hGameEnc]) p (hUnbSup _ ▸ hp)
    exact ⟨by rw [ctx.hSigG]; exact congrArg _ hCanon, hLenLe, hNext⟩
  have hQCaps : ∀ x : In, honestIn x → (BitCodec.encode x).length ≤ P_lk.n_in →
      ∀ j : Fin 4, j.val < modeNumClasses P_lk.mode →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW_raw)
            (R.evalKernel P_lk.w RAMMacros.none ws (fun _ => oa) x b.q_total))
          (fun t => liftPred (clsPred j) t = true) (P_lk.caps j) := by
    intro x hHx hx j hj; obtain ⟨i, hPredEq, hCapEq⟩ := hCapMap j hj; dsimp only [P_lk]; rw [hCapEq]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_)
      (hRed.res.queryCaps x hHx (by rw [hWireIn]; dsimp [P_lk] at hx; have := ctx.hnMin; have := ctx.hnIO_lo; omega) oa hAdvBnd ctx.hAdvOK i)
    rcases t with _ | q; · simp [liftPred] at ht
    · simp [liftPred, liftChalPred, ← hPredEq q] at ht ⊢; exact ht
  have hQLenR : ∀ (p_R : RAMProgram R.r) {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      (p_R = R.initP ∨ p_R = R.handleP ∨ p_R = R.finishP) → RAMDataFits P_lk.w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr) (c_R'.data.regs ptr + wordsFor P_lk.w (c_R'.data.regs len)), x < P_lk.bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain) (MainSecurity.unpackWords P_lk.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min P_lk.n_q (2 ^ P_lk.w - 1) := by
    intro _ _ _ len _ _ _ hFits _ _ _; have := hFits.1 len; dsimp [P_lk] at this ⊢; omega
  have hHalts := Link1Params.prog_halts R P_lk ws oa T_A b.q_total Sp_A T_H Q_L kindOf counts
    stepMax qInit qKind qFin Inv_loop ⟨rfl, rfl, rfl⟩ hLay hLawOut ctx.hLawG hNE_W hNotU hMode hFbSpec
    hWireIn hGameEnc hRunA_H hRunA_C hRunA_Eq hKindBnd hStepFuel hInitH hStepH hFinH (Or.inl hQL) hTL
  have hObs := fun x hx hHx =>
    Link1Params.prog_obs_honest R P_lk ws oa T_A b.q_total Sp_A T_H kindOf counts stepMax
      qInit qKind qFin Inv_loop Inv_honest ⟨rfl, rfl, rfl⟩ hLay ctx.hLawG hNE_W hMode hTH_fit hFbSpec
      hWireIn hWireAOut hWireOut hGameEnc hQLenR hRunA_H hRunA_C hRunA_Eq hFitA hKindBnd
      hStepFuel x hx (hInitH x hx) hStepH hFinH (hInitHonest x hHx) hStepHonest (hQCaps x hHx hx) hTL
  refine ⟨fun x => evalOracleRAM (spec := W) w RAMMacros.none P_lk.prog dOut T_H x,
    ⟨P_lk.totalAddrBound, linkRegs R.r (r_A + 1), P_lk.prog, dOut, hDL, fun x hx => ?_⟩,
    fun x j hj => P_lk.isQueryBoundP_evalOracleRAM T_H hFbSpec hMode hj dOut x,
    hObs, fun x impl hx hHx hImpl =>
      Computational.Proofs.WordRAM.Link.TransducerLink1.simulateQ_eq_of_honest impl hImpl (hObs x hx hHx)⟩
  obtain ⟨c₀, hLoad₀, hRun₀⟩ := hHalts x hx
  exact ⟨⟨c₀, hLoad₀,
    Computational.Proofs.WordRAM.Link.TransducerLink1.ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hRun₀⟩, rfl⟩

/-! ## §3. Tight 2-Stage Description Bound (`mkPrimLink2Params_desc_le_tight`) -/

private theorem mkPrimLink2Params_desc_le_tight
    {S : Setup} {D_tight D_A w n nIO T_A : ℕ} {b : QueryBudget} {r_A : ℕ} {p_A : RAMProgram r_A}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool} {R : TwoStageRAMTransducer}
    (hCert : TightCert2 D_tight R) (hw : RAMWordWindow w) (hnMax : n ≤ ramWireMax)
    (hnIO : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dAOut).length ≤ D_A)
    (hDef : dChBits.length ≤ 64 ∧ dOutBits.length ≤ 64 ∧ dAnsBits.length ≤ 64) :
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b)
      dAOut dAnsBits dChBits dOutBits
    ramProgramBits (linkProg1 P_lk R p_A) + ramProgramBits (linkProg2 P_lk R p_A) +
      dChBits.length + dOutBits.length ≤ pqxdhDescH D_tight D_A := by
  intro P_lk
  obtain ⟨N₀, nfbN₀, K_pc1, K_pc2, L1, L2, L3, L4, L5, L6, W_sum, Q1, Q2, H1, H2,
    hRaw, hN₀, hnfb, hK1, hK2, hS1, hS2, hDTight⟩ := hCert
  obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hABits : ramProgramBits p_A < 2 ^ 192 := by unfold Fits at hDA; omega
  have hW_lt := ramWidthOK_mul_lt hOK
  have hQ_lt : b.q_total < 2 ^ 192 := by
    have hLO : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) := by nlinarith
      clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits; omega
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by nlinarith
    exact lt_of_lt_of_le (by clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits; omega) hPowW
  have hnIO32 : nIO ≤ 2 ^ 21 := le_trans hnIO (Nat.max_le.2
    ⟨Nat.le_trans (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) _) (by decide), by decide⟩)
  have hBS2 : 2 ≤ P_lk.bankSize :=
    le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hBankLt : 2 ^ (w - 4) ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    have := wordsFor_le_self w nIO; dsimp [P_lk, mkPrimLink2Params, Link2Params.saveWords]; omega
  have hMem192 : P_lk.memTop < 2 ^ 192 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.memTop, Link2Params.abortOutBase,
      Link2Params.saveBase, Link2Params.x2SaveBase, Link2Params.bSaveBase,
      Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase] at hSaveLe ⊢
    clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits hQ_lt; omega
  have hL1 := hRaw.len1_le; have hL2 := hRaw.len2_le; have hL3 := hRaw.len3_le
  have hL4 := hRaw.len4_le; have hL5 := hRaw.len5_le; have hL6 := hRaw.len6_le
  have hW := hRaw.wide_le; have hQ1 := hRaw.qrys1_le; have hQ2 := hRaw.qrys2_le
  have hH1 := hRaw.hlts1_le; have hH2 := hRaw.hlts2_le; have hM := hRaw.macs_le
  have hCore := linkProg12_ramProgramBits_le_tight P_lk R p_A N₀ K_pc1 K_pc2 hN₀ hK1 hK2
    hRaw.r_eq hw64 hw192 hBS2 hMem192 (lt_of_le_of_lt hnIO32 (by decide))
    (lt_of_le_of_lt (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) 1) (by decide))
    hQ_lt hQ_lt hDef hABits
    (by clear hDTight hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
    (by clear hDTight hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
  dsimp only [P_lk, mkPrimLink2Params] at hCore
  have hM1 := Nat.mul_le_mul (max_cInstr_mono hnfb (c := 33 + (2 * K_pc1 + 2)))
    (show R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ L1 + L2 + L3 by omega)
  have hM2 := Nat.mul_le_mul (max_cInstr_mono hnfb (c := 33 + (2 * K_pc2 + 2)))
    (show R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ L4 + L5 + L6 by omega)
  have hMQ1 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * K_pc1 + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc1 + 2) by omega) hQ1
  have hMQ2 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * K_pc2 + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc2 + 2) by omega) hQ2
  have hMH1 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc1 + 2)) hH1
  have hMH2 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc2 + 2)) hH2
  have hMac0 : (60 + natFieldBits N₀) *
      (PqMFTightReloc.countMacro R.initP + PqMFTightReloc.countMacro R.handlePreP +
        PqMFTightReloc.countMacro R.chDoneP + PqMFTightReloc.countMacro R.resumeP +
        PqMFTightReloc.countMacro R.handlePostP + PqMFTightReloc.countMacro R.finishP) = 0 := by
    rw [Nat.eq_zero_of_le_zero hM, Nat.mul_zero]
  have hBA : 1024 * ramProgramBits p_A ≤ ramLinkFactor * D_A := by
    unfold ramLinkFactor; exact Nat.mul_le_mul_left 1024 (le_trans (Nat.le_add_right _ _) hBitsA)
  unfold pqxdhDescH ramComposeD; dsimp only [P_lk, mkPrimLink2Params]
  clear hPowW hW_lt hQ_lt hBankLt hMem192 hABits hS1 hS2 hK1 hK2 hN₀ hnfb hBS2 hSaveLe hDef; omega

/-! ## §4. All Tight Single-Stage Arm Linkers (`sig`, `gdh`, `ck`, `mk`, `int`) -/

/-- Tight `sig` native linker (shared by `KeyInd.sig` & `Auth.sig`). -/
theorem sig_link_tight {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {D_red D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
    {w n nIO q_off T_A D_A q_sig q_ddh q_prim : ℕ} {counts : Fin 2 → ℕ}
    {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (ctx : LinkGameCtx G S P b w n nIO q_off T_A D_A counts g_game oa advOK)
    {R_sig : OracleRAMTransducer} (hCert : TightCert1 D_tight R_sig)
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim] (sigWire g_game) R_sig advOK) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) sigNat ∧
      GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma P P.isValidDhTriple sigNat := by
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = sigChalPreds i q) ∧
        linkCaps j = (![q_sig, q_ddh, q_prim] : Fin 3 → ℕ) i := by
    rintro ⟨_ | _ | _ | _, hj4⟩ hj
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    pqxdhLink1_core_tight (Q_L := q_sig + q_ddh + q_prim) ctx (([] : Bytes), ([] : Bytes))
      (sigWire g_game) R_sig hCert le_rfl (by decide) (lawfulBitCodec_prod lawful_bytes lawful_bytes)
      rfl rfl rfl rfl rfl pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := ctx.hw.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega) hRed
  let sigNat : GapSigEufCmaAdv :=
    { run := fun pk => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk)
      q_sig := q_sig, q_ddh := q_ddh, q_prim := q_prim }
  refine ⟨sigNat, ⟨⟨?_, ?_, ?_⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ => rfl⟩, ?_⟩
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨1, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨2, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro pk; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB pk ⟨0, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · suffices hExp : gapSigEufCmaExp P P.isValidDhTriple
        (sigAdvOf w R_sig g_game oa b.q_total q_sig q_ddh q_prim) =
      gapSigEufCmaExp P P.isValidDhTriple sigNat by unfold GapSigEufCma; rw [hExp]
    unfold gapSigEufCmaExp
    refine OracleComp.bind_congr_of_forall_mem_support _ fun sk _ => ?_
    set pk := P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit ctx.hP sk
    set sigImpl : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
      let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
    set ddhImpl : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) =>
      pure (P.isValidDhTriple X Y Z)
    let chalImplS : QueryImpl (primSpec + sigAndDdhSpec) (StateT (List Bytes) ProbComp) :=
      (fun q₁ => ((primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp)) (.inr q₁)) + (sigImpl + ddhImpl)
    have hBSig : sigAndDdhAnsBudget =
        ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
      funext x; rcases x with _ | _ <;> rfl
    have hHonChal : ∀ s : List Bytes, True →
        ∀ (q : (primSpec + sigAndDdhSpec).Domain) out, out ∈ support ((chalImplS q).run s) →
          (SigDdhAnsHonest q out.1 ∧ ShortAnsAt (primSpec + sigAndDdhSpec)
            (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1) ∧ True := by
      intro s _ q out hout; refine ⟨?_, trivial⟩
      rcases q with q₁ | (⟨⟨m⟩⟩ | ⟨X, Y, Z⟩)
      · obtain ⟨ha, -⟩ := primBaseImpl_liftTarget_inr_mem hout
        exact ⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ out.1 ha)⟩
      · change out ∈ support ((sigImpl (.sign m)).run s) at hout
        simp only [sigImpl, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout; have hSL := sigSign_byte_len ctx.hP sk m r
        refine ⟨hSL, ?_⟩
        rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inl_iff]; unfold ShortAnsAt
        change (BitCodec.encode (SigQuery.sign m) ++ BitCodec.encode (P.sigSign sk m r)).length ≤ _
        rw [List.length_append, encode_bytes_len, hSL]; exact Nat.add_le_add_left (by dsimp; decide) _
      · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
        simp only [ddhImpl, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout
        refine ⟨trivial, ?_⟩
        rw [shortAnsAt_sum_inr_iff, hBSig, shortAnsAt_sum_inr_iff]; unfold ShortAnsAt
        change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤ _
        rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by dsimp; decide) _
    refine congrArg (· >>= _) ?_
    dsimp only [sigAdvOf, sigNat, sigWire, OracleRAMTransducer.eval]
    rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
      (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, trivial⟩) _ (fun j => by
        have hQ0 := hRed.res.queryCaps pk hHonPk (by dsimp [sigWire]; exact le_trans hFitPk (by have := ctx.hnMin; have := ctx.hnIO_lo; omega)) oa ctx.hAdvBnd ctx.hAdvOK j
        rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
        refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
        fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
          simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, sigChalPreds] at ht ⊢)) [] trivial]
    exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal
      (hObsH pk hFitPk hHonPk).symm [] trivial

/-- Tight `gdh` native linker (shared by `KeyInd.gdh` & `Auth.gdh`). -/
theorem gdh_link_tight {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {D_red D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
    {w n nIO q_off T_A D_A q_ddh q_sig q_prim : ℕ} {counts : Fin 2 → ℕ}
    {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (ctx : LinkGameCtx G S P b w n nIO q_off T_A D_A counts g_game oa advOK)
    {R_gdh : OracleRAMTransducer} (hCert : TightCert1 D_tight R_gdh)
    (hRed : RAMRedForAbstract D_red S b w n nIO q_off counts pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim] (gdhWire g_game) R_gdh advOK) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w (pqxdhTimeH S b q_off T_A nIO) (pqxdhDescH D_tight D_A) gdhNat ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat := by
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_sig, q_ddh, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .threeRightSum →
      ∃ i : Fin 3, (∀ q, clsPredThreeRightSum j q = gdhChalPreds i q) ∧
        linkCaps j = (![q_ddh, q_sig, q_prim] : Fin 3 → ℕ) i := by
    rintro ⟨_ | _ | _ | _, hj4⟩ hj
    · exact ⟨2, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨1, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · exact ⟨0, fun q => by rcases q with _ | (_ | _) <;> rfl, rfl⟩
    · simp [modeNumClasses] at hj; omega
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    pqxdhLink1_core_tight (Q_L := q_ddh + q_sig + q_prim) ctx ([] : Bytes)
      (gdhWire g_game) R_gdh hCert le_rfl (by decide) lawful_bytes rfl rfl rfl rfl rfl
      pqChalAnsBudget_eq_sigAndDdh
      (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh) (by decide)
      (modeSpec_threeRightSum primSpec sigOracleSpec gapDhOracleSpec (by have := ctx.hw.1; omega))
      hCapMap (by simp [modeCapTotal, linkCaps]; omega) hRed
  let gdhNat : GapDhWithSignAdv :=
    { run := fun U V => simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V))
      q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim }
  refine ⟨gdhNat, ⟨⟨?_, ?_, ?_⟩, le_rfl, le_rfl, le_rfl⟩, ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨2, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨1, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · intro U V; rw [isQueryBoundP_routeUnifAssoc]
    refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB (U, V) ⟨0, by decide⟩ (by simp [modeNumClasses]))
    rcases t with _ | (_ | (_ | _)) <;> exact ht
  · suffices hExp : gapDhWithSignExp P P.isValidDhTriple P.pow8
        (gdhAdvOf w R_gdh g_game oa b.q_total q_ddh q_sig q_prim) =
      gapDhWithSignExp P P.isValidDhTriple P.pow8 gdhNat by unfold GapDhWithSign; rw [hExp]
    unfold gapDhWithSignExp
    refine OracleComp.bind_congr_of_forall_mem_support _ fun u _ =>
      OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
    set U := P.x25519Base u; set V := P.x25519Base v
    obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit ctx.hP u v
    set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do
      let r ← sampleRandom64; return P.sigSign u m r
    set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
    have hHonImpl : ∀ q a, a ∈ support ((primImpl P + (sigImpl + ddhImpl)) q) →
        SigDdhAnsHonest q a ∧ ShortAnsAt (primSpec + sigAndDdhSpec)
          (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a := fun q a ha =>
      ⟨by rcases q with q₁ | (⟨⟨m⟩⟩ | _)
          · simp only [QueryImpl.add_apply_inl] at ha; exact ⟨P, ctx.hP, ctx.hSpqr, ha⟩
          · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigImpl, support_bind,
              Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at ha
            obtain ⟨r, -, rfl⟩ := ha; exact sigSign_byte_len ctx.hP u m r
          · trivial,
       answersFitAt_sum (primImpl_shortAnsAt ctx.hP ctx.hSpqr)
         (sigAndDdh_stateless_shortAnsAt ctx.hP u P.isValidDhTriple) q a ha⟩
    refine congrArg (· >>= _) ?_
    dsimp only [gdhAdvOf, gdhNat, gdhWire, OracleRAMTransducer.eval]
    rw [unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]; unfold capQ₀
    rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
    change simulateQ (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + (sigImpl + ddhImpl))) _ = _
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (fun q a ha => (hHonImpl q a ha).2) _ fun j => by
      have hQ0 := hRed.res.queryCaps (U, V) hHonUV (by dsimp [gdhWire]; exact le_trans hFitUV (by have := ctx.hnMin; have := ctx.hnIO_lo; omega)) oa ctx.hAdvBnd ctx.hAdvOK j
      rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> (rcases t with _ | (_ | (_ | _)) <;>
        simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, liftChalPred, gdhChalPreds] at ht ⊢)]
    exact (hObsP (U, V) _ hFitUV hHonUV hHonImpl).symm

/-- Tight `Auth.ck` native linker. -/
theorem auth_ck_link_tight {S : Setup} {P : Primitives} {D_red D_tight : ℕ}
    {b : QueryBudget} {w n T_A D_A : ℕ} {A : BoundedAdv (AuthAdversary S) b}
    (ctx : LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
      (authKindCounts b) (authGame S) A.1.run (AuthAdvOK S b))
    {R_ck : OracleRAMTransducer} (hCert : TightCert1 D_tight R_ck)
    (hRed : RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) R_ck (AuthAdvOK S b)) :
    let ck := ckAdvOf w R_ck (authGame S) A.1.run b.q_total (primQueryBudget S b)
    ∃ ckNat : PrfCkAdv,
      (ckNat.Bounded ∧ ckNat.q_prim ≤ primQueryBudget S b) ∧
      PrfCkNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n))
        (pqxdhDescH D_tight D_A) ckNat ∧
      PrfChainKey P ck ≤ PrfChainKey P ckNat := by
  let q_prim := primQueryBudget S b
  let linkCaps : Fin 4 → ℕ := ![q_prim, 0, 0, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .one →
      ∃ i : Fin 1, (∀ q, clsPredOne j q = primChalPreds i q) ∧ linkCaps j = (![q_prim] : Fin 1 → ℕ) i := by
    rintro ⟨_ | _, hj4⟩ hj; exact ⟨0, fun _ => rfl, rfl⟩; simp [modeNumClasses] at hj
  obtain ⟨g, hTarget, hQB, -, hObsP⟩ :=
    pqxdhLink1_core_tight (Q_L := q_prim) ctx false (ckWire (authGame S)) R_ck hCert le_rfl
      (by decide) lawfulBitCodec_bool rfl rfl rfl rfl rfl
      pqPrimAnsBudget_eq_primAnsBudget shortAnsNonemptyAt_primSpec (by decide)
      (modeSpec_one primSpec (by have := ctx.hw.1; omega)) hCapMap
      (by simp [modeCapTotal, linkCaps]) hRed
  let ckNat : PrfCkAdv := { dist := fun mkSeed ck => g (mkSeed, ck), q_prf := 1, q_prim := q_prim }
  refine ⟨ckNat, ⟨fun mkSeed ck => by
      refine isQueryBoundP_mono_pred _ (fun q hq => ?_) (hQB (mkSeed, ck) ⟨0, by decide⟩ (by simp [modeNumClasses]))
      cases q <;> exact hq, le_rfl⟩,
    ⟨g, hTarget, fun _ _ _ => rfl⟩, ?_⟩
  suffices hExp : prfCkExp P (ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim) = prfCkExp P ckNat by
    unfold PrfChainKey; rw [hExp]
  unfold prfCkExp
  refine OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun ckKey _ => ?_
  have hnIO_ge : ramWireMin ≤ authNIO n := le_trans ctx.hnMin (le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
  have hPairEq : ∀ (mkSeed ckNext : Bytes), mkSeed.length = 32 → ckNext.length = 32 →
      simulateQ (primBaseImpl P) ((ckAdvOf w R_ck (authGame S) A.1.run b.q_total q_prim).dist mkSeed ckNext) =
        simulateQ (primBaseImpl P) (ckNat.dist mkSeed ckNext) := by
    intro mkSeed ckNext hM hC; obtain ⟨hHonIn, hFitIn⟩ := ckPair_honest_and_fit hM hC
    dsimp only [ckAdvOf, ckNat, OracleRAMTransducer.eval, primBaseImpl]
    have hBr : (ckWire (authGame S)).bridge = unifBridge primSpec := rfl
    rw [hBr, simulateQ_unifBridge_toQueryImpl]; unfold capQ₀
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt ctx.hP ctx.hSpqr) _ fun j => by
      fin_cases j
      have hQ0 := hRed.res.queryCaps (mkSeed, ckNext) hHonIn
        (by dsimp [ckWire, MainSecurity.nativeWire]; exact le_trans hFitIn hnIO_ge) A.1.run ctx.hAdvBnd ctx.hAdvOK 0
      rw [pqPrimAnsBudget_eq_primAnsBudget] at hQ0
      refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      cases t <;> simp [isPrimQuery₀, liftChalPred, primChalPreds] at ht ⊢]
    exact (hObsP (mkSeed, ckNext) (primImpl P) hFitIn hHonIn
      (fun q a ha => ⟨⟨P, ctx.hP, ctx.hSpqr, ha⟩, primImpl_shortAnsAt ctx.hP ctx.hSpqr q a ha⟩)).symm
  cases bBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r1 hr1 =>
      OracleComp.bind_congr_of_forall_mem_support _ fun r2 hr2 => ?_
    simp only [pure_bind]; rw [hPairEq r1 r2 (sampleBytes32_len hr1) (sampleBytes32_len hr2)]
  · simp only [↓reduceIte, pure_bind]
    obtain ⟨hS32, hN32⟩ := chainKdf_byte_lens ctx.hP ckKey; rw [hPairEq _ _ hS32 hN32]

private theorem prf2_link_core_tight {ι₂ : Type} {W₂ : OracleSpec ι₂}
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)] [∀ t : W₂.Domain, Inhabited (W₂.Range t)]
    {S : Setup} {P : Primitives} {D_red D_tight : ℕ} {b : QueryBudget} {w n T_A D_A : ℕ}
    {A : BoundedAdv (AuthAdversary S) b}
    (ctx : LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
      (authKindCounts b) (authGame S) A.1.run (AuthAdvOK S b))
    {ansW₂ : W₂.Domain → ℕ} (hAnsEq : pqChalAnsBudget = ansBudgetSum primAnsBudget ansW₂)
    (hNE₂ : ShortAnsNonemptyAt W₂ ansW₂)
    {honestW : (q : (primSpec + W₂).Domain) → (primSpec + W₂).Range q → Prop}
    {chalPreds : Fin 2 → (primSpec + W₂).Domain → Bool}
    (hPred0 : ∀ q, clsPredTwoSum ⟨0, by decide⟩ q = chalPreds 1 q)
    (hPred1 : ∀ q, clsPredTwoSum ⟨1, by decide⟩ q = chalPreds 0 q)
    (wire : TransducerWireSpec (authSpec S) (primSpec + W₂) (unifSpec + primSpec + W₂) Unit Unit Bool Bool)
    (hWireEq : wire.cIn.encode = BitCodec.encode ∧ wire.cAOut.encode = BitCodec.encode ∧
      wire.cOut.decodeOut = decodeOrDefault false ∧ wire.cOut.decode = BitCodec.decode ∧
      wire.game = authGame S ∧ wire.bridge.toQueryImpl = routeUnifAssoc primSpec W₂)
    {R : OracleRAMTransducer} (hCert : TightCert1 D_tight R)
    (hRed : RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest honestW chalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      wire R (AuthAdvOK S b)) :
    let q_prf := S.N_recv_tot + 1; let q_prim := primQueryBudget S b
    ∃ g : Unit → OracleComp (unifSpec + (primSpec + W₂)) Bool,
      TargetRAMWithin (primSpec + W₂) w 0 (ansBudgetSum primAnsBudget ansW₂)
        (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n)) (q_prf + q_prim)
        (pqxdhDescH D_tight D_A) g ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec W₂) (g ())) (fun t => t.isRight = true) q_prf ∧
      IsQueryBoundP (simulateQ (routeUnifAssoc primSpec W₂) (g ())) (fun t => isPrimQuery t = true) q_prim ∧
      (∀ {St : Type} (s0 : St) (Inv : St → Prop), Inv s0 →
          ∀ (implPrf : QueryImpl W₂ (StateT St ProbComp)),
          (∀ s, Inv s → ∀ q out, out ∈ support ((implPrf q).run s) →
            honestW (.inr q) out.1 ∧ ShortAnsAt W₂ ansW₂ q out.1 ∧ Inv out.2) →
          (∀ (q₁ : primSpec.Domain) a, a ∈ support (primImpl P q₁) → honestW (.inl q₁) a) →
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implPrf)
          (capQ₀ ![fun q => q.isRight, isPrimQuery] ![q_prf, q_prim]
            (R.eval w RAMMacros.none wire (fun _ => A.1.run) () b.q_total))).run s0 =
        (simulateQ (((primBaseImpl P).liftTarget (StateT St ProbComp)) + implPrf)
          (simulateQ (routeUnifAssoc primSpec W₂) (g ()))).run s0) := by
  intro q_prf q_prim
  let linkCaps : Fin 4 → ℕ := ![q_prim, q_prf, 0, 0]
  have hCapMap : ∀ j : Fin 4, j.val < modeNumClasses .twoSum →
      ∃ i : Fin 2, (∀ q, clsPredTwoSum j q = chalPreds i q) ∧ linkCaps j = (![q_prf, q_prim] : Fin 2 → ℕ) i := by
    rintro ⟨_ | _ | _, hj4⟩ hj; · exact ⟨1, hPred0, rfl⟩
    · exact ⟨0, hPred1, rfl⟩
    · simp [modeNumClasses] at hj
  obtain ⟨g, hTarget, hQB, hObsH, -⟩ :=
    pqxdhLink1_core_tight (Q_L := q_prf + q_prim) (n_in := 0) ctx false wire R hCert
      (Nat.zero_le _) (by decide) lawfulBitCodec_bool
      hWireEq.1 hWireEq.2.1 hWireEq.2.2.1 hWireEq.2.2.2.1 hWireEq.2.2.2.2.1
      hAnsEq (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec hNE₂) (by decide)
      (modeSpec_twoSum primSpec W₂ (by have := ctx.hw.1; omega)) hCapMap
      (by simp [modeCapTotal, linkCaps]; omega) hRed
  refine ⟨g, hTarget,
    by rw [isQueryBoundP_routeUnifAssoc]; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB () ⟨1, by decide⟩ (by simp [modeNumClasses])); rcases t with _ | (_ | _) <;> exact ht,
    by rw [isQueryBoundP_routeUnifAssoc]; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (hQB () ⟨0, by decide⟩ (by simp [modeNumClasses])); rcases t with _ | (_ | _) <;> exact ht,
    ?_⟩
  intro St s0 Inv hNil implPrf hHonPrf hInPrim
  let chalImplS : QueryImpl (primSpec + W₂) (StateT St ProbComp) :=
    (fun q₁ => ((primBaseImpl P).liftTarget (StateT St ProbComp)) (.inr q₁)) + implPrf
  have hHonChal : ∀ s : St, Inv s →
      ∀ (q : (primSpec + W₂).Domain) out, out ∈ support ((chalImplS q).run s) →
        (honestW q out.1 ∧ ShortAnsAt (primSpec + W₂) (ansBudgetSum primAnsBudget ansW₂) q out.1) ∧ Inv out.2 := by
    intro s hs q out hout; rcases q with q₁ | q₂
    · obtain ⟨ha, hsEq⟩ := primBaseImpl_liftTarget_inr_mem hout; rw [hsEq]
      exact ⟨⟨hInPrim q₁ out.1 ha, (shortAnsAt_sum_inl_iff ..).2 (primImpl_shortAnsAt ctx.hP ctx.hSpqr q₁ out.1 ha)⟩, hs⟩
    · obtain ⟨hE, hSh, hs'⟩ := hHonPrf s hs q₂ out hout
      exact ⟨⟨hE, (shortAnsAt_sum_inr_iff ..).2 hSh⟩, hs'⟩
  dsimp only [OracleRAMTransducer.eval]; rw [hWireEq.2.2.2.2.2]; unfold capQ₀
  rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, simulateQ_routeUnifAssoc_split]
  rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P)
    (fun s hs q out hout => ⟨(hHonChal s hs q out hout).1.2, (hHonChal s hs q out hout).2⟩) _ (fun j => by
      have hQ0 := hRed.res.queryCaps () trivial (by rw [hWireEq.1]; exact Nat.zero_le _) A.1.run (hWireEq.2.2.2.2.1 ▸ ctx.hAdvBnd) ctx.hAdvOK j
      rw [hAnsEq] at hQ0; refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
      fin_cases j <;> rcases t with _ | (q₁ | q₂)
      · simp [assocDom] at ht
      · simp [assocDom] at ht
      · have h1 : chalPreds 0 (.inr q₂) = true := (hPred1 (.inr q₂)).symm
        change liftChalPred (chalPreds 0) (.inr (.inr q₂)) = true; simp [liftChalPred, h1]
      · simp [assocDom, isPrimQuery] at ht
      · have h0 : chalPreds 1 (.inl q₁) = true := (hPred0 (.inl q₁)).symm
        change liftChalPred (chalPreds 1) (.inr (.inl q₁)) = true; simp [liftChalPred, h0]
      · simp [assocDom, isPrimQuery] at ht) s0 hNil]
  exact simulateQ_stateful_eq_of_honest (primBaseImpl_liftTarget_inl_run P) hHonChal
    (hObsH () (by rfl) trivial).symm s0 hNil

private theorem prfCache_step {K V : Type} {P_v : V → Prop}
    (b : Bool) (real : K → V) (samp : ProbComp V) (pred : K × V → Bool)
    (hReal : ∀ k, P_v (real k)) (hSamp : ∀ v ∈ support samp, P_v v)
    (s : List (K × V)) (hs : ∀ e ∈ s, P_v e.2) (k : K) (out : V × List (K × V))
    (h1 : b = true → out = (real k, s))
    (h2 : b = false → (∀ k' v, s.find? pred = some (k', v) → out = (v, s)) ∧
      (s.find? pred = none → ∃ v ∈ support samp, out = (v, (k, v) :: s))) :
    P_v out.1 ∧ (∀ e ∈ out.2, P_v e.2) := by
  cases b
  · rcases hf : s.find? pred with _ | ⟨k', v⟩
    · obtain ⟨v, hv, rfl⟩ := (h2 rfl).2 hf
      exact ⟨hSamp v hv, fun e he => by rcases List.mem_cons.mp he with rfl | hr; exact hSamp v hv; exact hs e hr⟩
    · obtain rfl := (h2 rfl).1 k' v hf; exact ⟨hs (k', v) (List.mem_of_find?_eq_some hf), hs⟩
  · obtain rfl := h1 rfl; exact ⟨hReal k, hs⟩

/-- Tight `Auth.msgk` native linker. -/
theorem auth_mk_link_tight {S : Setup} {P : Primitives} {D_red D_tight : ℕ}
    {b : QueryBudget} {w n T_A D_A : ℕ} {A : BoundedAdv (AuthAdversary S) b}
    (ctx : LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
      (authKindCounts b) (authGame S) A.1.run (AuthAdvOK S b))
    {R_mk : OracleRAMTransducer} (hCert : TightCert1 D_tight R_mk)
    (hRed : RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) R_mk (AuthAdvOK S b)) :
    let mk := mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)
    ∃ mkNat : PrfMsgKeysAdv,
      (mkNat.Bounded ∧ mkNat.q_prf ≤ S.N_recv_tot + 1 ∧ mkNat.q_prim ≤ primQueryBudget S b) ∧
      PrfMsgKeysNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n))
        (pqxdhDescH D_tight D_A) mkNat ∧
      PrfMsgKeys P mk ≤ PrfMsgKeys P mkNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hSim⟩ :=
    prf2_link_core_tight ctx pqChalAnsBudget_eq_prfMsgKeys shortAnsNonemptyAt_prfMsgKeys
      (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl)
      (mkWire (authGame S)) ⟨rfl, rfl, rfl, rfl, rfl, unifAssocBridge_toQueryImpl primSpec prfMsgKeysSpec⟩
      hCert hRed
  let mkNat : PrfMsgKeysAdv :=
    { run := simulateQ (routeUnifAssoc primSpec prfMsgKeysSpec) (g ())
      q_prf := S.N_recv_tot + 1, q_prim := primQueryBudget S b }
  refine ⟨mkNat, ⟨⟨hQ1, hQ2⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfMsgKeysExp P (mkAdvOf w R_mk (authGame S) A.1.run b.q_total
      (S.N_recv_tot + 1) (primQueryBudget S b)) = prfMsgKeysExp P mkNat by unfold PrfMsgKeys; rw [hExp]
  unfold prfMsgKeysExp
  let P_mk : MessageKeys → Prop := fun m => m.cipherKey.length = 32 ∧ m.macKey.length = 32 ∧ m.iv.length = 16
  have hSampMk : ∀ m ∈ support sampleMessageKeys80, P_mk m := fun m hm => by
    simp only [sampleMessageKeys80, sampleBytes32, support_bind, Set.mem_iUnion, support_map,
      Set.mem_image, support_pure, Set.mem_singleton_iff] at hm
    obtain ⟨c, ⟨vc, -, rfl⟩, mk, ⟨vm, -, rfl⟩, iv, ⟨viv, -, rfl⟩, rfl⟩ := hm
    simp [P_mk, word256ToBytes, word128ToBytes]
  exact OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun mkSeed _ => congrArg (· >>= _) <|
      hSim [] (fun s => ∀ e ∈ s, P_mk e.2) (fun _ h => by simp at h) _
        (fun s hs ⟨sv⟩ out hout => by
          obtain ⟨hV, hs'⟩ := prfCache_step bBit (fun k : List.Vector UInt8 32 => P.deriveMsgKeys mkSeed (some k.toList))
            sampleMessageKeys80 (fun x => x.1 == sv) (fun k => deriveMsgKeys_exact_lens ctx.hP mkSeed (some k.toList)) hSampMk s hs sv out
            (fun hb => by subst hb; simpa [StateT.run_pure] using hout)
            (fun hb => by
              subst hb; dsimp only at hout; simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
              exact ⟨fun _ _ hf => by rw [hf] at hout; simpa [StateT.run_pure] using hout,
                fun hf => by
                  rw [hf] at hout; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
                  obtain ⟨⟨v, s'⟩, hv, _, rfl, rfl⟩ := hout
                  change (v, s') ∈ support (sampleMessageKeys80 >>= fun a => pure (a, s)) at hv
                  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
                  obtain ⟨v', hv', rfl, -⟩ := hv; exact ⟨v, hv', rfl⟩⟩)
          refine ⟨hV, ?_, hs'⟩; unfold ShortAnsAt
          change (BitCodec.encode (PrfMsgKeysQuery.derive sv) ++ BitCodec.encode out.1).length ≤
            (BitCodec.encode (PrfMsgKeysQuery.derive sv)).length + 2 ^ 17
          rw [List.length_append]
          exact Nat.add_le_add_left ((encode_msgKeys_len_le ⟨hV.1.le, hV.2.1.le, hV.2.2.le⟩).trans (by decide)) _)
        (fun _ _ ha => ⟨P, ctx.hP, ctx.hSpqr, ha⟩)

/-- Tight `Auth.int` native linker. -/
theorem auth_int_link_tight {S : Setup} {P : Primitives} {D_red D_tight : ℕ}
    {b : QueryBudget} {w n T_A D_A : ℕ} {A : BoundedAdv (AuthAdversary S) b}
    (ctx : LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
      (authKindCounts b) (authGame S) A.1.run (AuthAdvOK S b))
    {R_int : OracleRAMTransducer} (hCert : TightCert1 D_tight R_int)
    (hRed : RAMRedForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) R_int (AuthAdvOK S b)) :
    let int := intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1) (primQueryBudget S b)
    ∃ hmNat : PrfHmacAdv,
      (hmNat.Bounded ∧ hmNat.q_prf ≤ S.N_recv_tot + 1 ∧ hmNat.q_prim ≤ primQueryBudget S b) ∧
      PrfHmacNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n))
        (pqxdhDescH D_tight D_A) hmNat ∧
      PrfHmac P int ≤ PrfHmac P hmNat := by
  obtain ⟨g, hTarget, hQ1, hQ2, hSim⟩ :=
    prf2_link_core_tight ctx pqChalAnsBudget_eq_prfHmac shortAnsNonemptyAt_prfHmac
      (fun q => by rcases q with _ | _ <;> rfl) (fun q => by rcases q with _ | _ <;> rfl)
      (intWire (authGame S)) ⟨rfl, rfl, rfl, rfl, rfl, unifAssocBridge_toQueryImpl primSpec prfHmacSpec⟩
      hCert hRed
  let hmNat : PrfHmacAdv :=
    { run := simulateQ (routeUnifAssoc primSpec prfHmacSpec) (g ())
      q_prf := S.N_recv_tot + 1, q_prim := primQueryBudget S b }
  refine ⟨hmNat, ⟨⟨hQ1, hQ2⟩, le_rfl, le_rfl⟩, ⟨g, hTarget, rfl⟩, ?_⟩
  suffices hExp : prfHmacExp P (intAdvOf w R_int (authGame S) A.1.run b.q_total
      (S.N_recv_tot + 1) (primQueryBudget S b)) = prfHmacExp P hmNat by unfold PrfHmac; rw [hExp]
  unfold prfHmacExp
  exact OracleComp.bind_congr_of_forall_mem_support _ fun bBit _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun kKey _ => congrArg (· >>= _) <|
      hSim [] (fun s => ∀ e ∈ s, e.2.length = 32) (fun _ h => by simp at h) _
        (fun s hs ⟨msg⟩ out hout => by
          obtain ⟨hV, hs'⟩ := prfCache_step bBit (hmacSha256Ref P kKey) sampleBytes32 (fun x => x.1 == msg)
            (fun m => by simp [hmacSha256Ref, sha256Ref, fitBytesRef_length])
            (fun t ht => sampleBytes32_len ht) s hs msg out
            (fun hb => by subst hb; simpa [StateT.run_pure] using hout)
            (fun hb => by
              subst hb; dsimp only at hout; simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
              exact ⟨fun _ _ hf => by rw [hf] at hout; simpa [StateT.run_pure] using hout,
                fun hf => by
                  rw [hf] at hout; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
                  obtain ⟨⟨v, s'⟩, hv, _, rfl, rfl⟩ := hout
                  change (v, s') ∈ support (sampleBytes32 >>= fun a => pure (a, s)) at hv
                  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv
                  obtain ⟨v', hv', rfl, -⟩ := hv; exact ⟨v, hv', rfl⟩⟩)
          refine ⟨hV, ?_, hs'⟩; unfold ShortAnsAt
          change (BitCodec.encode (PrfHmacQuery.eval msg) ++ BitCodec.encode out.1).length ≤
            (BitCodec.encode (PrfHmacQuery.eval msg)).length + 2 ^ 17
          rw [List.length_append, encode_bytes_len, hV]; exact Nat.add_le_add_left (by decide) _)
        (fun _ _ ha => ⟨P, ctx.hP, ctx.hSpqr, ha⟩)

/-! ## §5. All Tight Two-Stage Arm Linkers (`shcr`, `Auth.cpa`) -/

/-- Tight `shcr` native linker (shared by `KeyInd.shcr` & `Auth.shcr`). -/
theorem shcr_link_tight {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {D_red D_tight : ℕ} {S : Setup} {P : Primitives} {b : QueryBudget}
    {w n nIO q_off T_A D_A : ℕ} {counts : Fin 2 → ℕ}
    {g_game : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (hExec : Link2ExecSound S)
    (ctx : LinkGameCtx G S P b w n nIO q_off T_A D_A counts g_game oa advOK)
    {R_shcr : TwoStageRAMTransducer} (hCert : TightCert2 D_tight R_shcr)
    (hOK_shcr : RAMRed2ForAbstract D_red S b w n nIO q_off counts ShcrIn₁Honest ShcrIn₂Honest
      (primQueryBudget S b) (shcrWire g_game) R_shcr (fun _ => True) advOK) :
    let shcr := shcrAdvOf w R_shcr g_game oa b.q_total (primQueryBudget S b)
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b q_off T_A nIO))
        (pqxdhDescH D_tight D_A) shcrNat ∧
      KemShCr P shcr ≤ KemShCr P shcrNat := by
  obtain ⟨dAnsBits, hdAns8, ans₀, hAns₀⟩ := ctx.hDefaultG
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, _⟩ := ctx.hAdv
  have hRunA := hRunA0 () (by decide)
  let T_H := pqxdhTimeH S b q_off T_A nIO
  let dCh : Bytes := []; let dOut : Bytes := []
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
    (BitCodec.encode dCh) (BitCodec.encode dOut)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ :=
    hExec.shcr_exec ctx.hP ctx.hSpqr dAnsBits ctx.hLawG ctx.hEncPos ctx.hSigG ctx.hGameEnc
      ctx.hGameKindLt ⟨ans₀, hAns₀⟩ ctx.hw ctx.hnMin ctx.hnMax ctx.hnIO_lo ctx.hqOff ctx.hOK
      (p_length_lt_pow_of_bits_local p_A ctx.hDA (by omega)) hdAns8
      ⟨hRunA.1, hRunA.2.1, hRunA.2.2, ctx.hAdvBnd, ctx.hAdvOK, ctx.hAdvMono⟩ hOK_shcr
  refine ⟨mkShcrNat P_lk R_shcr p_A T_H (primQueryBudget S b),
    ⟨mkShcrNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := ctx.hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_shcr p_A T_H, le_rfl⟩,
    ⟨linkChooseW P_lk R_shcr p_A dCh T_H, linkFindW P_lk R_shcr p_A dOut T_H,
      ⟨linkRegs R_shcr.r (r_A + 2), linkProg1 P_lk R_shcr p_A, linkProg2 P_lk R_shcr p_A,
       dCh, dOut, id, T_H, T_H, Sp, by unfold twoStageTimeH; dsimp only [T_H]; omega,
       mkPrimLink2Params_desc_le_tight hCert ctx.hw ctx.hnMax ctx.hnIO_hi ctx.hOK ctx.hDA hBitsA
         ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩,
       fun x₁ hx₁ => ⟨hHalts x₁ hx₁, by
         unfold eqOnAnsAt; dsimp only [mkShcrNat, linkChooseW, P_lk, mkPrimLink2Params]
         rw [Functor.map_map]; rfl⟩,
       fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hAdvLe⟩

/-- Tight `Auth.cpa` native linker. -/
theorem auth_cpa_link_tight {S : Setup} {P : Primitives} {D_red D_tight : ℕ}
    {b : QueryBudget} {w n T_A D_A : ℕ} {A : BoundedAdv (AuthAdversary S) b}
    (hExec : Link2ExecSound S) (hn : authWireMin ≤ n)
    (ctx : LinkGameCtx (authSpec S) S P b w n (authNIO n) (b.q_ro + b.q_roRoot) T_A D_A
      (authKindCounts b) (authGame S) A.1.run (AuthAdvOK S b))
    {R_cpa : TwoStageRAMTransducer} (hCert : TightCert2 D_tight R_cpa)
    (hOK_cpa : RAMRed2ForAbstract D_red S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R_cpa
      (cpaChOK n) (AuthAdvOK S b)) :
    let cpa := cpaAdvOf w R_cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
    ∃ cpaNat : AeadIndCpaAdv,
      (cpaNat.Bounded ∧ cpaNat.q_prim ≤ primQueryBudget S b) ∧
      AeadCpaNativeRAMWithin w n
        (twoStageTimeH (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A (authNIO n)))
        (pqxdhDescH D_tight D_A) cpaNat ∧
      AeadIndCpa P cpa ≤ AeadIndCpa P cpaNat := by
  let nIO := authNIO n
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, _⟩ := ctx.hAdv
  have hRunA := hRunA0 () (by decide)
  obtain ⟨dAnsBits, hdAns8, ans₀, hAns₀⟩ := ctx.hDefaultG
  let dCh : Bytes × Bytes × Bytes := ([], [], []); let dOut : Bool := false
  let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
    (BitCodec.encode dCh) (BitCodec.encode dOut)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := hExec.cpa_exec ctx.hP ctx.hSpqr dAnsBits ⟨ans₀, hAns₀⟩
    ctx.hw hn ctx.hnMax ctx.hOK (p_length_lt_pow_of_bits_local p_A ctx.hDA (by omega)) hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, ctx.hAdvBnd, ctx.hAdvOK⟩ hOK_cpa
  refine ⟨mkCpaNat P_lk R_cpa p_A n T_H (primQueryBudget S b),
    ⟨mkCpaNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := ctx.hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_cpa p_A T_H, le_rfl⟩,
    ⟨mkCpaNat_support_choose P_lk R_cpa p_A n T_H (primQueryBudget S b),
      linkChooseWCpa P_lk R_cpa p_A n T_H, linkFindW P_lk R_cpa p_A dOut T_H,
      ⟨linkRegs R_cpa.r (r_A + 2), linkProg1 P_lk R_cpa p_A, linkProg2 P_lk R_cpa p_A,
       dCh, dOut, id, T_H, T_H, Sp, by unfold twoStageTimeH; dsimp only [T_H, nIO]; omega,
       mkPrimLink2Params_desc_le_tight hCert ctx.hw ctx.hnMax le_rfl ctx.hOK ctx.hDA hBitsA
         ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩, ?_, fun _ _ _ => rfl⟩,
      by dsimp only [mkCpaNat, linkChooseWCpa]; rw [Functor.map_map, Functor.map_map],
      fun _ _ _ => rfl⟩, hAdvLe⟩
  rintro ⟨⟩ hx₁; have hH0 := hHalts () hx₁
  refine ⟨?_, ?_⟩
  · obtain ⟨c₀, hLoad, hRun⟩ := hH0
    have hPostImp : ∀ (fuel : ℕ) (cfg : RAMCfg (linkRegs R_cpa.r (r_A + 2)))
        {post₁ post₂ : List Bool → RAMSnapshot (linkRegs R_cpa.r (r_A + 2)) → Prop},
        (∀ o s, post₁ o s → post₂ o s) →
        ramRunHaltsAt primSpec w (linkProg1 P_lk R_cpa p_A) T_H (primQueryBudget S b) Sp primAnsBudget (fun _ => True) post₁ fuel cfg →
        ramRunHaltsAt primSpec w (linkProg1 P_lk R_cpa p_A) T_H (primQueryBudget S b) Sp primAnsBudget (fun _ => True) post₂ fuel cfg := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ h; exact False.elim h
      | succ f ih =>
          intro cfg _ _ hImp h
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => ?_⟩
          have hs := h.2.2.2.2.2 st hst
          cases st with
          | fault => exact hs
          | next c' => exact ih c' hImp hs
          | halt out c' => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hImp _ _ hs.2.2.2.2⟩
    exact ⟨c₀, hLoad, hPostImp T_H c₀ (fun _ _ hp => ⟨let ⟨c, rem, hD, _⟩ := hp.1; ⟨c, rem, hD⟩, hp.2⟩) hRun⟩
  · have hSupp := evalRAMPhase_supportAnsAt_of_halts hH0
    unfold eqOnAnsAt; dsimp only [mkCpaNat, linkChooseWCpa, linkChooseW, P_lk, mkPrimLink2Params, dCh]
    rw [Functor.map_map, Functor.map_map, simulateQ_map, simulateQ_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
    obtain ⟨⟨c, rem, hDec, hChOK⟩, _⟩ := hSupp o ho
    dsimp only [Function.comp, id_eq]
    rw [show decodeOrDefault (([] : Bytes), ([] : Bytes), ([] : Bytes)) o.1 = c by simp [decodeOrDefault, hDec], clampCpa_eq_self hChOK]

end Computational.Proofs.WordRAM.Compile.PqMFTightLink
