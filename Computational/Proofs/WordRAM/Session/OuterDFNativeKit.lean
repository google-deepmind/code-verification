/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import re-exports f8ChalQC, dfChalQC, dfSessQueryCode, fig8ChalAnsA, and fig8DFChalAnsA used in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import re-exports native phase codecs for SessG (e2eSessionCodec) and Fig8DFG (fig8SmCodecDF)
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import re-exports spqrChainAddEpochDomSer, mkSessQueryCodeAll, and sessRedGenOK1_allTags
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Native WordRAM Kit for `OuterDFSlice` (`sLayPt` Codecs, All-Tag `SessOp` Serializer, Challenger `RedGenOK1`)

**Not trusted.**

Combines `OuterDFNativeKitSpqr` (all-tag `mkSessQueryCodeAll` including `.spqr .spqrChainAddEpoch`)
with `Fig8ChallCodecs` (`f8ChalQC`, `dfChalQC`, `dfSessQueryCode`) to export closed `QueryCodeOKOn`
and `RedGenOK1 35` instances at `RAMMacros.none` (`64 ≤ w ≤ 192`):

* `f8SessQueryCodeAll` & `f8SessQueryCodeAll_ok`: all 32 primitive tags + all 5 `Fig8G` challenger
  tags (`simFig8`).
* `dfSessQueryCodeAll` & `dfSessQueryCodeAll_ok`: all 32 primitive tags + all 6 `Fig8DFG` challenger
  tags (`simDeliverForge`).
* `sessRedGenOK1_fig8`: closed all-tag `RedGenOK1 35` for any `atomicSessionOps` reduction targeting
  `fig8SmIface` (`simFig8`).
* `sessRedGenOK1_fig8DF`: closed all-tag `RedGenOK1 35` for any `atomicSessionOps` reduction
  targeting `fig8SmIfaceDF` (`simDeliverForge`).
* `fig8RedGenOK1_fig8DF`: closed `RedGenOK1 35` for any `atomicFig8Ops` reduction targeting
  `fig8SmIfaceDF` (`challSimDF`).
* `mkSessQueryCodeAll_queryR`: reduces `QueryR C_R` on `mkSessQueryCodeAll` to the challenger tags
  `∀ g₀, chalQC.rQ g₀ + 2 ≤ C_R`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros)
open ReductionDsl (CostedReduction GameCodec Iface Ty atomicFig8Ops atomicSessionOps atomicSig
  fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC dfChalQC_ok dfSessQueryCode
  dfSessQueryCode_okOn f8ChalQC f8ChalQC_ok fig8CapNat fig8ChalAnsA fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8DFG_sigma_split fig8G_sigma_split
  fig8ToSessOps_redOps fig8UnliftedOpB reSampQC reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC
  sessFlatTag sessPureExtCode sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  mkSessQueryCodeAll_ok sessRedGenOK1_allTags)

namespace Computational.Proofs.WordRAM.Session.OuterDFNativeKit

/-- Every primitive tag in `mkSessQueryCodeAll` (including `.spqr .spqrChainAddEpoch`) has `rQ = 1`,
so `QueryR C_R` (`3 ≤ C_R`) reduces purely to the challenger tags `∀ g₀, chalQC.rQ g₀ + 2 ≤ C_R`. -/
theorem mkSessQueryCodeAll_queryR {ℓ w primCap C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeAll hI w hw0 primCap chalQC)) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · cases o <;> (show 1 + 2 ≤ C_R; omega)
    · cases o <;> (show 1 + 2 ≤ C_R; omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · show 1 + 2 ≤ C_R; omega
    · exact hChal g₀

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` (`Fig8G Pt ℓ`), covering all 32
primitive ops (including `.spqr .spqrChainAddEpoch`) plus all 5 challenger tags via `f8ChalQC`. -/
@[expose] def f8SessQueryCodeAll {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll (fig8SmWireBij ℓ Pt) w hw0 cap (f8ChalQC w hw0 cap capNat)

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` (`Fig8DFG Pt ℓ`), covering all 32
primitive ops (including `.spqr .spqrChainAddEpoch`) plus all 6 challenger tags via `dfChalQC`. -/
@[expose] def dfSessQueryCodeAll {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll (fig8SmDFWireBij ℓ Pt) w hw0 cap (dfChalQC w hw0 cap capNat)

/-- **Closed all-tag `QueryCodeOKOn ... (fun _ => True)` for `f8SessQueryCodeAll`.** -/
theorem f8SessQueryCodeAll_ok {ℓ w cap capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA w cap capNat) B (fun _ => True)
      (reSampQC f (f8SessQueryCodeAll w hw0 cap capNat)) :=
  mkSessQueryCodeAll_ok hw0 hcap hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) (fig8ChalAnsA w cap capNat)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (f8ChalQC w hw0 cap capNat) M
    (f8ChalQC_ok hw0 hcap hcapNat hLawfulPt hPt M)

/-- **Closed all-tag `QueryCodeOKOn ... (fun _ => True)` for `dfSessQueryCodeAll`.** -/
theorem dfSessQueryCodeAll_ok {ℓ w cap capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat) B (fun _ => True)
      (reSampQC f (dfSessQueryCodeAll w hw0 cap capNat)) :=
  mkSessQueryCodeAll_ok hw0 hcap hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (fig8DFChalAnsA w cap capNat)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (dfChalQC w hw0 cap capNat) M
    (dfChalQC_ok hw0 hcap hcapNat hLawfulPt hPt M)

/-- **Closed `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) for ANY `atomicFig8Ops` reduction
targeting `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`, e.g. `challSimDF`!).** -/
theorem fig8RedGenOK1_fig8DF {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (fig8DFChalAnsA w cap capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode w hw0 cap capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fig8SmDFWireBij ℓ Pt) (dfSessQueryCode w hw0 cap capNat)
    (fun g => sessFlatTag g = true) (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀) (dfSessQueryCode_okOn hw0 hcap hcapNat hLawfulPt hPt RAMMacros.none)

end Computational.Proofs.WordRAM.Session.OuterDFNativeKit
