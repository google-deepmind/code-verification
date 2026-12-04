/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import flatPtCodecCode and spkLeakRedUParams appear in exported theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall appears in exported theorems
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import SampW / SampL appear in exported theorems
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps

/-!
# `SessStaticOK` for `spkLeakRedU` (`Session/SpkLeakUSessStaticOK`)

**Not trusted.** Static code caps (`Σ ramProgramBits ≤ 2 ^ 55`, `Σ length ≤ 2 ^ 42`) for

  `compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w (spkLeakRedUParams …) (spkLeakRedUAtomicProg ℓ)`

(the `spkLeakRedU` field of `dynSessionRAMRedsTight`, `#22`), via
`SessStaticOKGeneric.compileRedB_sessStaticOK_of` at `N = 2 ^ 192 + 2 ^ 37`, `C = 4225`,
`cP = 1600`, `D = 2`, `Qr = 7`, `Nn = 16`, `Lw = 16`, `Wop = 0`.

The lifted reduction is the constant 16-node program `spkLeakUPreReSampProg` (no `.op` nodes, no
literals), so all program-size premises are closed by `rfl`. The `ExtCodeC` is used pre-`reSamp`
(`compilePureRestAdv` does not `reSamp`), so the sampler caps are transported from
`atomicSampCodeR` along the definitional `Eq.ndrec` of `preReSampAtomicSampCode`.

* `flatPtCodecCode_small`: `CodecSmall N` for `flatPtCodecCode`;
* `preReSampAtomicSampCode_sessRest_W` / `_L`: `SampW` / `SampL` of the pre-`reSamp` sampler code;
* `spkLeakRedU_sessStaticOK`: the main theorem.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (BV256 PtT Ty atomicSig atomicSessionOps extractPtPrfBaseIface)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extL compEMF_extR compEMF_extWOp_K)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryR SampL SampR SampW asmExtCodeC
  asmExtLC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L
  concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR_L
  atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (flatSerLen flatSer_len_eq navLen
  navStepsLen nativeRC_pcCaps sLayPtDesLen_eq sLayPtPlainLen aSortDesLen sp_flatSer
  sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withBaseSmp)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (preReSampAtomicSampCode regLen_ge13
  sLayPtPhaseDesLen sessPureExtCode)
open Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps (spkPureRestQueryCode_queryL
  spkPureRestQueryCode_queryW)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode liftRestRed_spkLeakU_eq
  spkLeakRedUParams spkLeakUCap spkLeakUPreReSampProg spkPhaseSlack spkPureRestQueryCode)

namespace Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK

/-! ## §1. `CodecSmall N` for `flatPtCodecCode` -/

/-- `CodecSmall N` for `flatPtCodecCode` (public copy of the `SpkSessPcCaps` private arms). -/
theorem flatPtCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (flatPtCodecCode ℓ Pt w hw0 tD tS) N := by
  have h1 : 1 ≤ N := by omega
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : adm ℓ Pt t = true
    · simp only [h, ↓reduceDIte] at ho ⊢
      unfold sLayPtPhaseDesLen at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN t (adm_noTbl t h) o
        (by simp only [Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesLen]; omega)
    · simp only [h]; trivial
  · dsimp only [flatPtCodecCode] at ho ⊢
    by_cases h : tyFlat t = true
    · simp only [h, ↓reduceDIte] at ho ⊢
      exact sp_nwSerCode _ regX o h1 hwN ho (sp_flatSer regLen_ge13 _ h [] _ (by omega))
    · simp only [h]; trivial

/-! ## §2. Exact codec lengths -/

theorem flatPt_desLen_unit {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .unit = 14 := by
  have hb : adm ℓ Pt Ty.unit = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen]

theorem flatPt_desLen_PtT {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (PtT (ℓ := ℓ) (Pt := Pt)) = 46 := by
  have hb : adm ℓ Pt (PtT (ℓ := ℓ) (Pt := Pt)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, PtT, aSortDesLen]

theorem flatPt_desLen_bool {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .bool = 30 := by
  have hb : adm ℓ Pt Ty.bool = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen]

theorem flatPt_serLen_bv256 {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen (BV256 (ℓ := ℓ) (Pt := Pt)) = 39 := by
  have hb : tyFlat (BV256 (ℓ := ℓ) (Pt := Pt)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [flatSer_len_eq, flatSerLen, navLen, navStepsLen, BV256]

theorem flatPt_serLen_bool {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .bool = 23 := by
  have hb : tyFlat (Ty.bool (S := atomicSig ℓ Pt)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [flatSer_len_eq, flatSerLen, navLen, navStepsLen]

/-! ## §3. Pre-`reSamp` sampler caps -/

section Samp

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `SampW N` for the pre-`reSamp` sampler code of `sessIface … (withBaseSmp extractPtPrfBaseIface)`
(definitionally `atomicSampCodeR`). -/
theorem preReSampAtomicSampCode_sessRest_W {N w : ℕ} (hw0 : 0 < w) (hN1 : 1 ≤ N)
    (hcap : wordCap w ≤ N) (h512 : 512 ≤ N) :
    SampW N (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0) :=
  ⟨fun s => (atomicSampCodeR_W
    (I := { sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)) with
      smp := Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
        ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) })
    hw0 hN1 hcap h512).primW s⟩

/-- `SampL C` (`75 ≤ C`) for the pre-`reSamp` sampler code. -/
theorem preReSampAtomicSampCode_sessRest_L {CL w : ℕ} (hw0 : 0 < w) (hw : 35 ≤ w) (hC : 75 ≤ CL) :
    SampL CL (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0) :=
  ⟨fun s => (atomicSampCodeR_L
    (I := { sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)) with
      smp := Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
        ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) })
    hw hC).len_le s⟩

end Samp

/-! ## §4. Main theorem -/

/-- Cost-light `.op` wide-bit weight (`6922 + 2 * cost` on the pure layer) on `atomicSessionOps`
(local copy of `OuterDFBankedCodeCaps.sessPureOpWK`). -/
@[expose] def spkUOpW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun o => 6922 + 2 * (ReductionDsl.atomicPureOps ℓ Pt).cost o) (fun _ => 0))
    (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

/-- **`SessStaticOK` for `spkLeakRedU`** (the `spkLeakRedU` field of `dynSessionRAMRedsTight`),
unconditional. -/
theorem spkLeakRedU_sessStaticOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK (compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by
    have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcapW : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  have h512 : 512 ≤ 2 ^ 192 + 2 ^ 37 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hℓN : 8 * ℓ ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hcapU : spkLeakUCap ≤ 2 ^ 192 + 2 ^ 37 := by unfold spkLeakUCap; norm_num
  -- abbreviations
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode
      (J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0)
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap)
    concreteCompMapCfmCode
  -- `ExtCode` caps
  have hEL : ExtL 4225 E :=
    sumInl_extL (sumInl_extL (sumInl_extL (sumInl_extL (compEMF_extL ℓ Pt w hw64 le_rfl))))
  have hER : ExtR 7 E :=
    sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR (compEMF_extR ℓ Pt w hw64))))
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (spkUOpW ℓ Pt) E :=
    sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp
      (compEMF_extWOp_K ℓ Pt w hw64 (by norm_num) hwN))))
  -- `ExtCodeC` caps
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) EC :=
    asmExtWC _ _ _ (by norm_num) (preReSampAtomicSampCode_sessRest_W hw0 (by norm_num) hcapW h512)
      (spkPureRestQueryCode_queryW hw0 hwN h512 hPtN hℓN hcapU) (concreteCompMapCfmCode_W (by norm_num))
  have hECL : ExtLC 4225 EC :=
    asmExtLC _ _ _ (by decide) (preReSampAtomicSampCode_sessRest_L hw0 (by omega) (by decide))
      (spkPureRestQueryCode_queryL le_rfl hw0) (concreteCompMapCfmCode_L (by decide))
  have hERC : ExtRC 7 EC :=
    asmExtRC _ _ _ (by decide) ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩
      ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩ (concreteCompMapCfmCode_R le_rfl)
  -- the lifted program
  have hRw := liftRestRed_spkLeakU_eq ℓ Pt C K Dh encPt encT decT lam
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT
      decT lam)
  let Rp := spkLeakUPreReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT
      decT lam)
  have nI : compNodes Rp.init = 7 := rfl
  have nS : compNodes Rp.handle = 7 := rfl
  have nF : compNodes Rp.finish = 2 := rfl
  have kI := compLen_le_nodes E EC (by decide) hEL hECL Rp.init
  have kS := compLen_le_nodes E EC (by decide) hEL hECL Rp.handle
  have kF := compLen_le_nodes E EC (by decide) hEL hECL Rp.finish
  -- codec lengths
  have dU := flatPt_desLen_unit (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dQ := flatPt_desLen_PtT (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dB := flatPt_desLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sR := flatPt_serLen_bv256 (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sB := flatPt_serLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n)
    (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  unfold compilePureRestAdv
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 7) (Nn := 16)
    (Lw := 16) (Wop := 0) (opW := spkUOpW ℓ Pt) E EC _ _ (by norm_num) (by norm_num) hwN
    (by decide) hEW hECW hEL hECL ?_ ⟨le_refl _, le_refl _, le_refl _⟩ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact nativeRC_pcCaps (cP := 1600) (by norm_num) E EC _ _
      (flatPtCodecCode_small hw0 hwN h512 hPtN hℓN) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dU, sR]; norm_num) (by rw [dQ, sR]; norm_num) (by rw [dB, sB]; norm_num)
      (by rw [hRw, dU, sR]; have k := kI; have n := nI; dsimp only [Rp] at k n; omega)
      (by rw [hRw, dQ, sR]; have k := kS; have n := nS; dsimp only [Rp] at k n; omega)
      (by rw [hRw, dB, sB]; have k := kF; have n := nF; dsimp only [Rp] at k n; omega)
  · rw [hRw]
    exact ⟨compReq_le_nodes E EC (by decide) hER hERC _,
      compReq_le_nodes E EC (by decide) hER hERC _, compReq_le_nodes E EC (by decide) hER hERC _⟩
  · rw [hRw]
    refine ⟨?_, ?_, ?_⟩
    · show True ∧ True ∧ True
      exact ⟨trivial, trivial, trivial⟩
    · show True ∧ True ∧ True
      exact ⟨trivial, trivial, trivial⟩
    · show True
      trivial
  · rw [hRw]
    change compNodes Rp.init + compNodes Rp.handle + compNodes Rp.finish ≤ 16
    omega
  · rw [hRw]
    change compLitW Rp.init + compLitW Rp.handle + compLitW Rp.finish ≤ 16
    have l0 : compLitW Rp.init + compLitW Rp.handle + compLitW Rp.finish = 0 := rfl
    omega

end Computational.Proofs.WordRAM.Session.SpkLeakUSessStaticOK
