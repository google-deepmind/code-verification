/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps  -- proof-setup: allow-public-import dynHop2PrgRedKTier1 and spkSwapHybridCount appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp  -- proof-setup: allow-public-import coinSmallTag, clampQueryCode, liftSessCoinBaseRed, and spkCapOpB appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkSessPcCaps  -- proof-setup: allow-public-import sessGameCodecCode appears in exported theorems
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinCapsOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `SessStaticOK` for the Hop-2 PRG coin reduction (`Session/SpkHop2PrgSessStaticOK`)

**Not trusted.** Static code caps (`Σ ramProgramBits ≤ 2 ^ 55`, `Σ length ≤ 2 ^ 42`) for

  `compileSessCoinBase w (dynHop2CoinParamsTight … j) (dynHop2PrgRedKTier1 … j)` (`#22`),

via `SessStaticOKGeneric.compileRedB_sessStaticOK_of` at `N = 2 ^ 192 + 2 ^ 37`, `C = 4225`,
`cP = 1600`, `D = 2`, `Qr = 16`, `Wop = 155922` (`sessSpqrOpWK`), `Nn = 64 · 7758016`,
`Lw = 12 · 7758016`.

* `hop2Coin_sessStaticOK_of`: the generic statement for any coin reduction `R` with
  `RedOps spkCapOpB R`, `R.size ≤ 7758016`, and input deserializer length `≤ 1500`;
* `hop2PrgK_sessStaticOK_of`: the `dynHop2PrgRedKTier1` instance.

The only open premises are `QueryW` / `QueryL` for the `coinSmallTag`-clamped tight coin query
code (`hQW`, `hQL`; H-C's clamp lane). The compiled transducer is first rewritten onto that clamped
`ExtCodeC` (`SessCoinQueryClamp.compileRedB_reSampAsm_clamp_eq`, legal since every query of the
lifted reduction is `coinSmallTag`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (BV256 Comp CostedReduction Ty atomicSessionOps atomicSig coinOnlyIface
  e2eSessionCodec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryR QueryW SampR asmExtCodeC
  asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L
  concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode sLayPtDesLen_eq
  sLayPtPlainLen aSortDesLen)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessCoinBaseRed reSampEC
  sessCoinBaseIface sessCoinBaseReSampFn)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size
  compLitW_liftSessCoinBase_finish_le compLitW_liftSessCoinBase_handle_le
  compLitW_liftSessCoinBase_init_le compNodes_liftSessCoinBase_finish_le
  compNodes_liftSessCoinBase_handle_le compNodes_liftSessCoinBase_init_le)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (reSamp_liftSessCoinBaseRed_opWK)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryL sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq hop2Coin_redQueriesIn_small)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkExtCode (preReSampAtomicSampCode
  reSampEC_sessCoinBase_eq sLayPtPhaseDesLen)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps (compLitW_unqueryPtEqC_eq
  dynHop2PrgRedKTier1_size_le_tight hop2ExtCode_extWOp_K)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (compNodes_unqueryPtEqC_le
 compOps_unqueryPtEqC compileSessCoinBase_hop2_eq hop2ExtCode hop2ExtCode_extL hop2ExtCode_extR16
 mkHop2CoinParamsTight oPtEq ptEqTagCoin? reSampC_unqueryPtEqC_eq unqueryPtEqC unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (hop2Prg_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessPcCaps (spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compReq_reSampC
  spkSessFB spkSessHB spkSessTD spkSessTS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (hop2ChallTy)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK

/-! ## §1. Frame-window (`ExtRC 16`) bound for the unclamped coin `ExtCodeC` -/

/-- `SampR 16` for the pre-reSamp atomic sampler code (public copy of a `SpkHop2PtEqKit`
private). -/
theorem preReSampAtomicSampCode_R16' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) :
    SampR 16 (preReSampAtomicSampCode
      (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0) :=
  ⟨fun _ => by change 1 + 2 ≤ 16; decide⟩

/-- `QueryR 16` for `sessCoinBaseQueryCodeTight` (public copy of a `SpkHop2PtEqKit` private). -/
theorem sessCoinBaseQueryCodeTight_R16' (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessCoinBaseQueryCodeTight]
      by_cases ho : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by
          cases o <;> first | rfl | exact absurd rfl ho
        subst ho'
        have hf : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat .spqrChainAddEpoch =
            false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · change 1 + 2 ≤ 16; decide
    · exact nomatch g₀

/-- Per-comp `compReq ≤ 16 · compNodes` for the reSamp'd, `.ptEq`-unqueried coin comps. -/
theorem hop2Coin_compReq_le_nodes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
        ptEqTagCoin? (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0) cm)) ≤
      16 * compNodes
        (unqueryPtEqC (J := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
          ptEqTagCoin? (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
            cm)) := by
  rw [← reSampC_unqueryPtEqC_eq, compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16) (hop2ExtCode_extR16 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16' w hw0)
      (sessCoinBaseQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16)))
    _

/-! ## §2. Input deserializer length -/

/-- The Hop-2 dynamic input `(idA, idB, (k, (c₀, c₁)))` deserializes in `≤ 1500` instructions. -/
theorem hop2Prg_desLen_rIn_le {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen
      (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) ≤ 1500 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen
    (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) ≤ 1500
  have hb : adm ℓ Pt (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, BV256, aSortDesLen]
  norm_num

/-! ## §3. Generic coin-reduction `SessStaticOK` -/

/-- **`SessStaticOK` for any `mkHop2CoinParamsTight` coin reduction** with `spkCapOpB` ops,
`size ≤ 7758016`, and input deserializer length `≤ 1500`, given `QueryW` / `QueryL` of the
`coinSmallTag`-clamped tight coin query code. -/
theorem hop2Coin_sessStaticOK_of {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by
    have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  -- abbreviations
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let qc := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
    rfl w hw0
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
  let Ruq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? Rl
  have hU := hop2Coin_redQueriesIn_small f ptEqTagCoin? hRO
  -- ops
  have hOpsL := reSamp_liftSessCoinBaseRed_opWK hℓ f hRO
  have hPtW : sessSpqrOpWK ℓ Pt
      (oPtEq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam)) ≤ 155922 := Nat.zero_le _
  have hOps : CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Ruq.init ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Ruq.handle ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Ruq.finish :=
    ⟨compOps_unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? hPtW hOpsL.1,
      compOps_unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? hPtW hOpsL.2.1,
      compOps_unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? hPtW hOpsL.2.2⟩
  -- nodes
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have nI := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.init
  have nS := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.handle
  have nF := compNodes_unqueryPtEqC_le (J := reSampI _ f) ptEqTagCoin? Rl.finish
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init :=
    compNodes_liftSessCoinBase_init_le f R
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle :=
    compNodes_liftSessCoinBase_handle_le f R
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish :=
    compNodes_liftSessCoinBase_finish_le f R
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have hNI : compNodes Ruq.init ≤ 64 * R.init.size := by
    change compNodes (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.init) ≤ _; omega
  have hNS : compNodes Ruq.handle ≤ 64 * R.handle.size := by
    change compNodes (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.handle) ≤ _; omega
  have hNF : compNodes Ruq.finish ≤ 64 * R.finish.size := by
    change compNodes (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.finish) ≤ _; omega
  have hNodes : compNodes Ruq.init + compNodes Ruq.handle + compNodes Ruq.finish ≤ 496513024 := by
    omega
  -- literal widths
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init :=
    compLitW_liftSessCoinBase_init_le f R
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle :=
    compLitW_liftSessCoinBase_handle_le f R
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish :=
    compLitW_liftSessCoinBase_finish_le f R
  have zI := compLitW_le_four_size R.init
  have zS := compLitW_le_four_size R.handle
  have zF := compLitW_le_four_size R.finish
  have eI := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.init
  have eS := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.handle
  have eF := compLitW_unqueryPtEqC_eq (J := reSampI _ f) ptEqTagCoin? Rl.finish
  have hLit : compLitW Ruq.init + compLitW Ruq.handle + compLitW Ruq.finish ≤ 93096192 := by
    change compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.init) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.handle) +
      compLitW (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? Rl.finish) ≤ _
    omega
  -- `ExtWC` / `ExtLC` of the clamped `ExtCodeC`
  have hECW : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtLC 4225
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtLC _ _ _ (by decide) (atomicSampCodeR_L (by omega) (by decide))
      ⟨hQL.len_le⟩ (concreteCompMapCfmCode_L (by decide))
  have hEL : Computational.Proofs.WordRAM.Compile.CodeSizeCompile.ExtL 4225 E :=
    hop2ExtCode_extL hw64 le_rfl
  -- `compLen` of the unclamped phases (for the `nativeRC` pc caps)
  have cI := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Ruq.finish hU.finish).1
  have kI := compLen_le_nodes E _ (by decide) hEL hECL Ruq.init
  have kS := compLen_le_nodes E _ (by decide) hEL hECL Ruq.handle
  have kF := compLen_le_nodes E _ (by decide) hEL hECL Ruq.finish
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessDst)
    (xI := Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessXI ℓ q n)
    (xS := Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessXS ℓ q n)
    (xF := Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessFB; omega)
    (by unfold spkSessHB; omega)
    (by unfold Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Ruq hrIn
    (by rw [cI]; omega) (by rw [cS]; omega) (by rw [cF]; omega)
  -- `compReq` (clamp-invariant)
  have qI := hop2Coin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init
  have qS := hop2Coin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle
  have qF := hop2Coin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish
  rw [compileSessCoinBase_hop2_eq hw0 R]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f coinSmallTag sc qc concreteCompMapCfmCode E Ruq _ hU]
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 16)
    (Nn := 496513024) (Lw := 93096192) (Wop := 155922) (opW := sessSpqrOpWK ℓ Pt)
    E _ Ruq _ (by omega) (by omega) hwN (by decide) (hop2ExtCode_extWOp_K hw64 hwN) hECW hEL hECL
    hpc ⟨le_refl _, le_refl _, le_refl _⟩ ?_ hOps hNodes hLit (by omega) (by omega)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [← compReq_reSampAsm_clamp_eq]; exact qI
  · rw [← compReq_reSampAsm_clamp_eq]; exact qS
  · rw [← compReq_reSampAsm_clamp_eq]; exact qF

/-! ## §4. The `dynHop2PrgRedKTier1` instance -/

/-- **`SessStaticOK` for the Hop-2 PRG coin reduction** (`j < spkSwapHybridCount`), given `QueryW` /
`QueryL` of the `coinSmallTag`-clamped tight coin query code. The params are stated as
`mkHop2CoinParamsTight … (dynHop2PrgRedKTier1 … j)`, which is `dynHop2CoinParamsTight … j`
by `rfl`. -/
theorem hop2PrgK_sessStaticOK_of {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  exact hop2Coin_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (hop2Prg_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrgRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prg_desLen_rIn_le hw0) hQW hQL

/-- **`SessStaticOK` for the Hop-2 PRG coin reduction** (`j < spkSwapHybridCount`),
unconditional: `hQW` / `hQL` discharged by `SessCoinQueryCaps`. -/
theorem hop2PrgK_sessStaticOK {ℓ w n qep q j : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hj : j < spkSwapHybridCount) :
    SessStaticOK (compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) :=
  hop2PrgK_sessStaticOK_of hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
    (sessCoinBaseQueryCodeTight_clamp_queryW hw0 (by have := hWin.2; omega) (by omega)
      (by omega) (by omega) (by omega))
    (sessCoinBaseQueryCodeTight_clamp_queryL hw0 le_rfl)

end Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK
