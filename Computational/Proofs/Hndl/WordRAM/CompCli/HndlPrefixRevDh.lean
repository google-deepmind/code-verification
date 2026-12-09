/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import InvN, InOK, Hmax appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, RAMPhaseMPrimWordsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import dhSecretsArmS, natSerSufS appear in public defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys -- proof-setup: allow-public-import PrefixKeyKiAndShortInv appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public static bounds
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public static bounds
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Zero-Query Sum-Clamped `.revealDhSecrets` Word-RAM Handlers (`HndlPrefixRevDh`)

Builds standalone, 100% deterministic, zero-query Word-RAM phase programs `revDhPreProg` (Stage 1)
and `revDhPostProg` (Stage 2) that read the 4 X25519 secret scalar lists (`ikDhSks`, `spkSks`,
`opkSks`, `ekSks`) directly from the persistent `PrefixExecSigmaTy` state in `regSt` without
mutating any persistent state or heap below `regHp`, sum-clamping the total returned scalar count
to `nDh := min (min b.q_on b.q_total) S.N_dh` using O(1) `Expr.take` so that:

1. **Unconditional wire-length & time bounds (even on dishonest inputs):** under
   `PrefixKeyKiAndShortInv`, every returned scalar has length `≤ 32` bytes and the sum of all 4
   list lengths is `≤ nDh`, so the serialized `.dhSecretsResp` bit length is `≤ 290 * nDh + 14`
   (`≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets))`), serializer work is
   `≤ 50 * nIO + 2000`, and total execution time is `≤ 105 * nIO + 10_000` (fitting inside the
   `120 * nIO + 10_000_000` headroom of `HndlPrefixCompiledPack` with zero `wrapHaltCapConst`).
2. **Exact honest semantics:** whenever the state's 4 scalar lists satisfy the honest budget
   `principals.length + spkBundles.length + opkEntries.length + sessions.length ≤ nDh` (and
   per-table Setup capacities), every `.take` / `.mapB` is lossless, so `revDhPreProg` emits
   `false :: BitCodec.encode (KeyIndResponse.dhSecretsResp ...)` and `revDhPostProg` emits
   `BitCodec.encode (KeyIndResponse.dhSecretsResp ...)`, matching
   `bhHndlPrefixRedWithSessionTracked` identically.
3. **Zero-query `RAMPhaseHaltsStepAt`, `RAMPhaseMPrimCountAt 0`, `RAMPhaseMPrimWordsAt 0`,
   arbitrary `RAMPhaseCanonQueriesWhere`, and `InvN` preservation (`k + 1 → k`)** plus compact
   relocation bounds (`length ≤ 1400`, `ramProgramBits ≤ 100_000`, `relocPhaseBitsTight ≤ 750_000`,
   `0` queries, `1` halt).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWordWindow
  ShortAnsAt evalRAMPhase natToBits packBits ramCanonQueriesWhere ramInstrBits ramLoad
  ramProgramBits ramRunPhase ramRunWithin ramStepWithin supportAnsAt unpackWords wordsFor)
open _root_.ReductionDsl (Env Expr Sig Ty atomicPureOps atomicSig bits dhSecretsT)
open _root_.SignalPqxdh (Bytes KeyIndResponse QueryBudget Setup)
open CryptoVerification.E2E (keyIndReductionBudget)
open CryptoVerification.E2E.RAM (BhG MPrimG SessG bhGame)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprLitW exprNodes wideSum
  ramProgramBits_le_wide)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP compileExpr_genW
  smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.Interface (FrameDiscipline FrameRepr Repr ValFitsW
  exprFitsW numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extW)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree isQuery)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK Repr_valFitsW
  SerHaltPost finLoadCode finLoadCode_exec finLoadCode_safe loadCfg ramLoad_eq regC regLen regOut
  regSt regT regX stStoreCode stStoreCode_exec stStoreCode_safe writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc ramLoad_time
  ramRunWithin_halt)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_mono Repr_stable Repr_transfer Repr_update
  Safe SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched TouchedBelow
  blockTouched_of_det execs_touchedBelow isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileExpr_okOnT loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (finLoadCode_instrsTouchedBelow
  finLoadCode_isSimpleAll ramLoad_touched_lt stStoreCode_instrsTouchedBelow
  supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (NatSerHaltPreS dhSecretsArmS
  dhSecretsArmS_t natSerHaltS_spec natSerSufS natSerSufS_length natSerSufS_touched qfree_natSerSufS
  sp_dhSecretsArmS sp_natSerSufS)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (plainExt_loopBase
  plainGen_compileExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerST nsersPrefixed
  nsersPrefixed_t noTblBitSlope noTblConst noTblLen noTblSer_bits noTblSer_len noTblSer_time_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append progHaltCount progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (encode_nat_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_wrConstSeq)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some ramRunWithin_runIn runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)

/-! ## §1. Sum-Clamped `.revealDhSecrets` Extraction Expression -/

section SumClampedExpr

variable (S : Setup) (ℓ : ℕ) (Pt : Type)

/-- Context `[PrefixExecSigmaTy S ℓ Pt, .unit]` for the standalone `.revealDhSecrets` handler. -/
abbrev RevDhCtx : List (Ty (atomicSig ℓ Pt)) := [PrefixExecSigmaTy S ℓ Pt, .unit]

/-- Extract `st : e2eKeyIndStateTy ℓ S` from `s0 : PrefixExecSigmaTy S ℓ Pt`. -/
@[expose] def revDhStE {Γ : List (Ty (atomicSig ℓ Pt))}
    (sE : Expr (atomicPureOps ℓ Pt) Γ (PrefixExecSigmaTy S ℓ Pt)) :
    Expr (atomicPureOps ℓ Pt) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.fst sE))))))

/-- Sum-clamped extraction of the 4 X25519 secret scalar lists `(ikDhSks, spkSks, opkSks, ekSks)`
from `PrefixExecSigmaTy S ℓ Pt`, enforcing `ik.length + spk.length + opk.length + ek.length ≤ nDh`
unconditionally via O(1) `Expr.take` while agreeing identically with `pqxdhKeyIndImpl` on every
honest execution within `nDh`. Uses zero `.op` nodes (`exprExtra = 0`). -/
@[expose] def extractDhSecretsSumClampedE (nDh : ℕ) :
    Expr (atomicPureOps ℓ Pt) (RevDhCtx S ℓ Pt) (dhSecretsT (ℓ := ℓ) (Pt := Pt)) :=
  let st0 := revDhStE S ℓ Pt (.var .zero)
  let ikE := Expr.mapB (min nDh S.N_id) (.fst (.snd st0)) (.fst (.snd (.var .zero)))
  .letE ikE
    (let st1 := revDhStE S ℓ Pt (.var (.succ .zero))
     let rem1 := Expr.sub (.nat nDh) (.len (.var .zero))
     let spkRaw := Expr.mapB (min nDh S.N_spk_tot) (.fst (.snd (.snd st1)))
       (.fst (.snd (.var .zero)))
     .letE (.take rem1 spkRaw)
       (let st2 := revDhStE S ℓ Pt (.var (.succ (.succ .zero)))
        let rem2 := Expr.sub (.sub (.nat nDh) (.len (.var (.succ .zero)))) (.len (.var .zero))
        let opkRaw := Expr.mapB (min nDh S.N_opk_tot) (.fst (.snd (.snd (.snd st2))))
          (.fst (.snd (.var .zero)))
        .letE (.take rem2 opkRaw)
          (let st3 := revDhStE S ℓ Pt (.var (.succ (.succ (.succ .zero))))
           let rem3 := Expr.sub
             (.sub (.sub (.nat nDh) (.len (.var (.succ (.succ .zero)))))
               (.len (.var (.succ .zero))))
             (.len (.var .zero))
           let ekRaw := Expr.mapB (min nDh S.N_send_tot) (.fst (.snd (.snd (.snd (.snd st3)))))
             (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))))))
           .pair (.var (.succ (.succ .zero)))
             (.pair (.var (.succ .zero))
               (.pair (.var .zero) (.take rem3 ekRaw))))))

/-- Pure value returned by `extractDhSecretsSumClampedE S ℓ Pt nDh` on state `s`. -/
@[expose] def extractDhSecretsVal (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote :=
  (extractDhSecretsSumClampedE S ℓ Pt nDh).eval (.cons s (.cons () .nil))

/-- Corresponding `KeyIndResponse.dhSecretsResp` value for `extractDhSecretsVal`. -/
@[expose] def extractDhSecretsResp (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    KeyIndResponse :=
  let v := extractDhSecretsVal S ℓ Pt nDh s
  .dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2

theorem extractDhSecretsVal_eq (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    let st := s.1.2.2.2.2.2.1
    let l1 := (st.2.1.take (min nDh S.N_id)).map (fun e => e.2.1)
    let l2 := ((st.2.2.1.take (min nDh S.N_spk_tot)).map (fun e => e.2.1)).take (nDh - l1.length)
    let l3 := ((st.2.2.2.1.take (min nDh S.N_opk_tot)).map (fun e => e.2.1)).take
      (nDh - l1.length - l2.length)
    let l4 := ((st.2.2.2.2.1.take (min nDh S.N_send_tot)).map
      (fun e => e.2.2.2.2.2.2.2.2.2.1)).take (nDh - l1.length - l2.length - l3.length)
    extractDhSecretsVal S ℓ Pt nDh s = (l1, (l2, (l3, l4))) := by
  rfl

/-- Unconditional sum bound: the 4 extracted lists ALWAYS have total length `≤ nDh`. -/
theorem extractDhSecretsVal_sum_le (nDh : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    let v := extractDhSecretsVal S ℓ Pt nDh s
    v.1.length + v.2.1.length + v.2.2.1.length + v.2.2.2.length ≤ nDh := by
  dsimp only
  rw [extractDhSecretsVal_eq]
  dsimp only
  simp only [List.length_take, List.length_map]
  have h1 : min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length ≤ nDh :=
    le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have h2 := Nat.min_le_left (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length)
    (min (min nDh S.N_spk_tot) s.1.2.2.2.2.2.1.2.2.1.length)
  have h3 := Nat.min_le_left
    (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length -
      min (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length)
        (min (min nDh S.N_spk_tot) s.1.2.2.2.2.2.1.2.2.1.length))
    (min (min nDh S.N_opk_tot) s.1.2.2.2.2.2.1.2.2.2.1.length)
  have h4 := Nat.min_le_left
    (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length -
      min (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length)
        (min (min nDh S.N_spk_tot) s.1.2.2.2.2.2.1.2.2.1.length) -
      min (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length -
        min (nDh - min (min nDh S.N_id) s.1.2.2.2.2.2.1.2.1.length)
          (min (min nDh S.N_spk_tot) s.1.2.2.2.2.2.1.2.2.1.length))
        (min (min nDh S.N_opk_tot) s.1.2.2.2.2.2.1.2.2.2.1.length))
    (min (min nDh S.N_send_tot) s.1.2.2.2.2.2.1.2.2.2.2.1.length)
  omega

/-- Under `PrefixKeyKiAndShortInv`, every scalar in all 4 extracted lists has length `≤ 32` bytes. -/
theorem extractDhSecretsVal_short {nInst : ℕ} (nDh : ℕ)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hShort : PrefixKeyKiAndShortInv nInst s) :
    let v := extractDhSecretsVal S ℓ Pt nDh s
    (∀ x ∈ v.1, x.length ≤ 32) ∧
    (∀ x ∈ v.2.1, x.length ≤ 32) ∧
    (∀ x ∈ v.2.2.1, x.length ≤ 32) ∧
    (∀ x ∈ v.2.2.2, x.length ≤ 32) := by
  dsimp only
  rw [extractDhSecretsVal_eq]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    exact (hShort.1.2.1 e (List.mem_of_mem_take he)).1
  · intro x hx
    have hx' := List.mem_of_mem_take hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨e, he, rfl⟩
    exact hShort.1.2.2.1 e (List.mem_of_mem_take he)
  · intro x hx
    have hx' := List.mem_of_mem_take hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨e, he, rfl⟩
    exact hShort.2.stOpk_sk e (List.mem_of_mem_take he)
  · intro x hx
    have hx' := List.mem_of_mem_take hx
    rw [List.mem_map] at hx'
    rcases hx' with ⟨ie, hie, rfl⟩
    exact (hShort.2.stSess_short ie (List.mem_of_mem_take hie)).2.2.2.1

/-- Lossless honest evaluation: when the 4 state tables fit inside their Setup capacities and sum
to at most `nDh`, `extractDhSecretsVal` agrees identically with the unclamped 4-tuple of scalar
lists read by `pqxdhKeyIndImpl false S P .revealDhSecrets`. -/
theorem extractDhSecretsVal_honest_eq (nDh : ℕ) {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hId : s.1.2.2.2.2.2.1.2.1.length ≤ S.N_id)
    (hSpk : s.1.2.2.2.2.2.1.2.2.1.length ≤ S.N_spk_tot)
    (hOpk : s.1.2.2.2.2.2.1.2.2.2.1.length ≤ S.N_opk_tot)
    (hSend : s.1.2.2.2.2.2.1.2.2.2.2.1.length ≤ S.N_send_tot)
    (hSum : s.1.2.2.2.2.2.1.2.1.length + s.1.2.2.2.2.2.1.2.2.1.length +
      s.1.2.2.2.2.2.1.2.2.2.1.length + s.1.2.2.2.2.2.1.2.2.2.2.1.length ≤ nDh) :
    extractDhSecretsVal S ℓ Pt nDh s =
      (s.1.2.2.2.2.2.1.2.1.map (fun e => e.2.1),
       (s.1.2.2.2.2.2.1.2.2.1.map (fun e => e.2.1),
        (s.1.2.2.2.2.2.1.2.2.2.1.map (fun e => e.2.1),
         s.1.2.2.2.2.2.1.2.2.2.2.1.map (fun e => e.2.2.2.2.2.2.2.2.2.1)))) := by
  rw [extractDhSecretsVal_eq]
  have h1 : s.1.2.2.2.2.2.1.2.1.length ≤ min nDh S.N_id := by omega
  have h2 : s.1.2.2.2.2.2.1.2.2.1.length ≤ min nDh S.N_spk_tot := by omega
  have h3 : s.1.2.2.2.2.2.1.2.2.2.1.length ≤ min nDh S.N_opk_tot := by omega
  have h4 : s.1.2.2.2.2.2.1.2.2.2.2.1.length ≤ min nDh S.N_send_tot := by omega
  rw [List.take_of_length_le h1, List.take_of_length_le h2,
    List.take_of_length_le h3, List.take_of_length_le h4]
  have hL2 : (s.1.2.2.2.2.2.1.2.2.1.map (fun e => e.2.1)).length ≤
      nDh - (s.1.2.2.2.2.2.1.2.1.map (fun e => e.2.1)).length := by
    simp only [List.length_map]; omega
  rw [List.take_of_length_le hL2]
  have hL3 : (s.1.2.2.2.2.2.1.2.2.2.1.map (fun e => e.2.1)).length ≤
      nDh - (s.1.2.2.2.2.2.1.2.1.map (fun e => e.2.1)).length -
        (s.1.2.2.2.2.2.1.2.2.1.map (fun e => e.2.1)).length := by
    simp only [List.length_map]; omega
  rw [List.take_of_length_le hL3]
  have hL4 : (s.1.2.2.2.2.2.1.2.2.2.2.1.map (fun e => e.2.2.2.2.2.2.2.2.2.1)).length ≤
      nDh - (s.1.2.2.2.2.2.1.2.1.map (fun e => e.2.1)).length -
        (s.1.2.2.2.2.2.1.2.2.1.map (fun e => e.2.1)).length -
        (s.1.2.2.2.2.2.1.2.2.2.1.map (fun e => e.2.1)).length := by
    simp only [List.length_map]; omega
  rw [List.take_of_length_le hL4]

theorem extractDhSecretsSumClampedE_exprOps (nDh : ℕ) :
    ExprOps (fun _ => False) (extractDhSecretsSumClampedE S ℓ Pt nDh) := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, ExprOps]
  repeat (first | exact trivial | constructor)

theorem extractDhSecretsSumClampedE_exprExtra (nDh : ℕ)
    (ρ : Env (RevDhCtx S ℓ Pt)) :
    exprExtra (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ρ = 0 := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprExtra]
  have hLoop0 : ∀ {α : Type} (K : ℕ) (xs : List α),
      Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs (fun _ => 0) = 0 := by
    intro α K xs
    dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
    generalize xs.take K = ys
    induction ys with
    | nil => rfl
    | cons _ _ _ => simp
  simp only [hLoop0, Nat.add_zero]

theorem extractDhSecretsSumClampedE_cost_le (nDh : ℕ) :
    (extractDhSecretsSumClampedE S ℓ Pt nDh).cost ≤ 28 * nDh + 200 := by
  have h1 := Nat.min_le_left nDh S.N_id
  have h2 := Nat.min_le_left nDh S.N_spk_tot
  have h3 := Nat.min_le_left nDh S.N_opk_tot
  have h4 := Nat.min_le_left nDh S.N_send_tot
  have hb : bits nDh ≤ nDh + 1 := by
    unfold bits
    have := Nat.log_le_self 2 nDh
    omega
  dsimp only [extractDhSecretsSumClampedE, revDhStE, Expr.cost]
  omega

theorem extractDhSecretsSumClampedE_exprFitsW [BitCodec Pt] (w nDh : ℕ)
    (hnDh : Fits w nDh) (ρ : Env (RevDhCtx S ℓ Pt)) :
    exprFitsW w (aEnc ℓ Pt) (extractDhSecretsSumClampedE S ℓ Pt nDh) ρ := by
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprFitsW]
  refine ⟨⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩,
    ⟨⟨⟨hnDh, trivial⟩, ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩,
    ⟨⟨⟨⟨hnDh, trivial⟩, trivial⟩, ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩,
    ⟨trivial, trivial, trivial, ⟨⟨⟨⟨hnDh, trivial⟩, trivial⟩, trivial⟩,
      ⟨fits_mono hnDh (Nat.min_le_left _ _), ?_, fun _ _ => trivial⟩⟩⟩⟩⟩⟩ <;>
    exact trivial

theorem extractDhSecretsSumClampedE_len_req_litW (nDh : ℕ) :
    exprLen (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 1200 ∧
    exprReq (loopBase (atomicPureOps ℓ Pt)) (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 60 ∧
    exprLitW (extractDhSecretsSumClampedE S ℓ Pt nDh) ≤ 14 * bits nDh + 14 := by
  have hbm : ∀ a b : ℕ, bits (min a b) ≤ bits a := fun a b => by
    unfold bits
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_left a b)) 1
  have h1 := hbm nDh S.N_id
  have h2 := hbm nDh S.N_spk_tot
  have h3 := hbm nDh S.N_opk_tot
  have h4 := hbm nDh S.N_send_tot
  dsimp only [extractDhSecretsSumClampedE, revDhStE, exprLen, exprReq, exprLitW, loopBase,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.mapBLen,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.mapBReq]
  refine ⟨by decide, by decide, by clear * - h1 h2 h3 h4; omega⟩

end SumClampedExpr

/-! ## §2. Wire Bit-Length Bounds & `revDhPreSer` / `revDhPostSer` -/

section SerBounds

private theorem encode_bytes_len_le (x : Bytes) (hx : x.length ≤ 32) :
    (BitCodec.encode x).length ≤ 289 := by
  have h : ∀ xs : List UInt8, (BitCodec.encode xs).length = 9 * xs.length + 1 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change (true :: BitCodec.encode b ++ BitCodec.encode bs).length = 9 * (bs.length + 1) + 1
      have hb : (BitCodec.encode b).length = 8 := by
        change (BitCodec.encode b.toBitVec).length = 8
        exact Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length b.toBitVec
      rw [List.length_append, List.length_cons, hb, ih]
      omega
  rw [h x]; omega

private theorem encode_scalar_list_len_le (xs : List Bytes) (hxs : ∀ x ∈ xs, x.length ≤ 32) :
    (BitCodec.encode xs).length ≤ 290 * xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    change (true :: BitCodec.encode x ++ BitCodec.encode tl).length ≤ 290 * (tl.length + 1) + 1
    have hx := encode_bytes_len_le x (hxs x (by simp))
    have htl := ih (fun y hy => hxs y (by simp [hy]))
    rw [List.length_append, List.length_cons]
    omega

private theorem encode_nine_len_le : (BitCodec.encode (9 : ℕ)).length ≤ 10 := by
  rw [encode_nat_len]
  have hnb : (natToBits 9).length ≤ bits 9 :=
    Computational.Proofs.WordRAM.Compile.DescBits.natToBits_length_le_bits 9
  have hb9 : bits 9 = 4 := by decide
  omega

/-- Exact bit-length upper bound for any `.dhSecretsResp` whose scalars all have length `≤ 32`. -/
theorem encode_dhSecretsResp_len_le (l1 l2 l3 l4 : List Bytes)
    (h1 : ∀ x ∈ l1, x.length ≤ 32) (h2 : ∀ x ∈ l2, x.length ≤ 32)
    (h3 : ∀ x ∈ l3, x.length ≤ 32) (h4 : ∀ x ∈ l4, x.length ≤ 32) :
    (BitCodec.encode (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)).length ≤
      290 * (l1.length + l2.length + l3.length + l4.length) + 14 := by
  change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
  have h9 := encode_nine_len_le
  have hl1 := encode_scalar_list_len_le l1 h1
  have hl2 := encode_scalar_list_len_le l2 h2
  have hl3 := encode_scalar_list_len_le l3 h3
  have hl4 := encode_scalar_list_len_le l4 h4
  simp only [List.length_append]
  omega

/-- Stage-2 serializer for `.revealDhSecrets` (`dhSecretsArmS w` at `π = []`). -/
@[expose] def revDhPostSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] :=
  dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := [])

/-- Stage-1 serializer for `.revealDhSecrets` (`false :: revDhPostSer`, non-paused arm). -/
@[expose] def revDhPreSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] :=
  nsersPrefixed regLen_ge13 [false] (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := []))

theorem revDhPostSer_bits (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPostSer ℓ w Pt).bits v =
      BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  rcases v with ⟨l1, l2, l3, l4⟩
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
    ⟨trivial, trivial, trivial, trivial⟩ [] (l1, (l2, (l3, l4)))]
  change BitCodec.encode (9 : ℕ) ++
    (BitCodec.encode l1 ++ (BitCodec.encode l2 ++ (BitCodec.encode l3 ++ BitCodec.encode l4))) =
    BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4
  simp only [List.append_assoc]

theorem revDhPreSer_bits (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPreSer ℓ w Pt).bits v =
      false :: BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  change [false] ++ (revDhPostSer ℓ w Pt).bits v = _
  rw [revDhPostSer_bits]; rfl

theorem revDhPostSer_len_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (revDhPostSer ℓ w Pt).len ≤ 650 := by
  have h9 := encode_nine_len_le
  have hnt := noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ []
  have c0 : (navCode ([] : List Bool)).length = 1 := rfl
  have c1 : (navCode [false]).length ≤ 3 := navCode_length_le [false]
  have c2 : (navCode ([true] ++ [false])).length ≤ 5 := navCode_length_le [true, false]
  have c3 : (navCode ([true] ++ [true] ++ [false])).length ≤ 7 := navCode_length_le [true, true, false]
  have c4 : (navCode ([true] ++ [true] ++ [true])).length ≤ 7 := navCode_length_le [true, true, true]
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
  rw [hnt]
  simp only [noTblLen, List.nil_append, c0]
  omega

theorem revDhPreSer_len_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (revDhPreSer ℓ w Pt).len ≤ 665 := by
  have h := revDhPostSer_len_le ℓ w Pt
  dsimp only [revDhPreSer, nsersPrefixed]
  dsimp only [revDhPostSer] at h
  simp only [List.length_singleton]
  omega

theorem revDhPostSer_time_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPostSer ℓ w Pt).time v ≤
      50 * (BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2)).length + 350 := by
  rw [← revDhPostSer_bits ℓ w Pt v]
  have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ [] v
  have hsl : noTblBitSlope (dhSecretsT (ℓ := ℓ) (Pt := Pt)) = 50 := rfl
  have c1 : (navCode [false]).length ≤ 3 := navCode_length_le [false]
  have c2 : (navCode ([true] ++ [false])).length ≤ 5 := navCode_length_le [true, false]
  have c3 : (navCode ([true] ++ [true] ++ [false])).length ≤ 7 := navCode_length_le [true, true, false]
  have c4 : (navCode ([true] ++ [true] ++ [true])).length ≤ 7 := navCode_length_le [true, true, true]
  have hco : noTblConst (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [] ≤ 300 := by
    simp only [noTblConst, List.nil_append]
    omega
  have he9 := encode_nine_len_le
  rw [hsl] at ha
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed] at ha ⊢
  simp only [List.length_append]
  omega

theorem revDhPreSer_time_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (dhSecretsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (revDhPreSer ℓ w Pt).time v ≤
      50 * (BitCodec.encode (KeyIndResponse.dhSecretsResp v.1 v.2.1 v.2.2.1 v.2.2.2)).length + 370 := by
  have h := revDhPostSer_time_le ℓ w Pt v
  dsimp only [revDhPreSer, nsersPrefixed]
  dsimp only [revDhPostSer] at h
  simp only [List.length_singleton]
  omega

theorem revDhPostSer_t (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerST (revDhPostSer ℓ w Pt) :=
  dhSecretsArmS_t w

theorem revDhPreSer_t (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerST (revDhPreSer ℓ w Pt) :=
  nsersPrefixed_t regLen_ge13 [false] (dhSecretsArmS_t w)

theorem bhGame_decR_dhSecretsResp (S : Setup) (ℓ : ℕ) (l1 l2 l3 l4 : List Bytes) :
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) :=
      KeyIndResponse.dhSecretsResp l1 l2 l3 l4
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets))
        (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
          (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp) = resp :=
  Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nativeWire_decodeOut_encode
    Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse
    _ (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)

theorem bhAnsBudget_dhSecretsResp_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (l1 l2 l3 l4 : List Bytes)
    (h1 : ∀ x ∈ l1, x.length ≤ 32) (h2 : ∀ x ∈ l2, x.length ≤ 32)
    (h3 : ∀ x ∈ l3, x.length ≤ 32) (h4 : ∀ x ∈ l4, x.length ≤ 32)
    (hSum : l1.length + l2.length + l3.length + l4.length ≤ min (min b.q_on b.q_total) S.N_dh) :
    (BitCodec.encode (KeyIndResponse.dhSecretsResp l1 l2 l3 l4)).length ≤
      hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) := by
  have hLen := encode_dhSecretsResp_len_le l1 l2 l3 l4 h1 h2 h3 h4
  have hBK : min (min b.q_on b.q_total) S.N_dh ≤
      min (min (keyIndReductionBudget S qStart b).q_on
               (keyIndReductionBudget S qStart b).q_total) S.N_dh := by
    dsimp only [keyIndReductionBudget]; omega
  dsimp only [hndlBhAnsBudget]
  omega

end SerBounds

/-! ## §3. Standalone Phase Programs (`revDhPreProg`, `revDhPostProg`) & Static Bounds -/

section Programs

/-- Generic standalone zero-query phase program evaluating `extractDhSecretsSumClampedE`,
reloading `regSt := mem[regFp]` (`= snap.data.regs regSt`), and serializing via `S0`, preserving
`regSt` and all memory `< regHp`. -/
@[expose] def revDhPhaseProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) []) :
    RAMProgram numRegs :=
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
    (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  let oSuf := 6 + body.length
  let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
  pre ++ body ++ suf ++ [.halt regOut regLen]

/-- Stage-1 standalone `.revealDhSecrets` handler (`false :: encode dhSecretsResp`). -/
@[expose] def revDhPreProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (FB nDh : ℕ) :
    RAMProgram numRegs :=
  revDhPhaseProg S ℓ w Pt FB nDh (revDhPreSer ℓ w Pt)

/-- Stage-2 standalone `.revealDhSecrets` handler (`encode dhSecretsResp`). -/
@[expose] def revDhPostProg (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (FB nDh : ℕ) :
    RAMProgram numRegs :=
  revDhPhaseProg S ℓ w Pt FB nDh (revDhPostSer ℓ w Pt)

private theorem qfree_of_plainProg {r : ℕ} {p : RAMProgram r} (h : PlainProg p) : QFree p := by
  intro i hi
  have hp : isPlainInstr i = true := List.all_eq_true.mp h i hi
  cases i <;> simp [isPlainInstr, isQuery] at hp ⊢

private theorem advQuerySites_nil_of_qfree {r : ℕ} {p : RAMProgram r} (hq : QFree p) :
    ∀ pc, advQuerySitesAux pc p = [] := by
  induction p with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro pc
    have hi : isQuery i = false := hq i (by simp)
    have hr : QFree rest := fun j hj => hq j (by simp [hj])
    cases i <;> simp [isQuery, advQuerySitesAux] at hi ⊢ <;> exact ih hr (pc + 1)

private theorem advQuerySites_zero_of_qfree {r : ℕ} {p : RAMProgram r} (hq : QFree p) :
    ∀ pc, (advQuerySitesAux pc p).length = 0 := fun pc => by
  rw [advQuerySites_nil_of_qfree hq pc]; rfl

private theorem advHaltSites_nil_of_plainProg {r : ℕ} {p : RAMProgram r} (hp : PlainProg p) :
    ∀ pc, advHaltSitesAux pc p = [] := by
  induction p with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro pc
    have hi : isPlainInstr i = true := List.all_eq_true.mp hp i (by simp)
    have hr : PlainProg rest := List.all_eq_true.mpr fun j hj =>
      List.all_eq_true.mp hp j (by simp [hj])
    cases i <;> simp [isPlainInstr, advHaltSitesAux] at hi ⊢ <;> exact ih hr (pc + 1)

private theorem advHaltSites_zero_of_plainProg {r : ℕ} {p : RAMProgram r} (hp : PlainProg p) :
    ∀ pc, (advHaltSitesAux pc p).length = 0 := fun pc => by
  rw [advHaltSites_nil_of_plainProg hp pc]; rfl

private theorem advHaltSites_append {r : ℕ} (p₁ p₂ : RAMProgram r) :
    ∀ pc, (advHaltSitesAux pc (p₁ ++ p₂)).length =
      (advHaltSitesAux pc p₁).length + (advHaltSitesAux (pc + p₁.length) p₂).length := by
  induction p₁ with
  | nil => intro pc; simp [advHaltSitesAux]
  | cons i rest ih =>
    intro pc
    have h := ih (pc + 1)
    rw [show pc + 1 + rest.length = pc + (i :: rest).length by simp; omega] at h
    cases i <;> (simp [advHaltSitesAux, h]; try omega)

private theorem plainProg_app_loc {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) :=
  plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons_loc {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) := by
  simp only [PlainProg, List.all_cons, Bool.and_eq_true]
  exact ⟨hi, hp⟩

private theorem plainProg_iteC_loc {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC cnd o el th) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC
  exact plainProg_cons_loc rfl (plainProg_app_loc (hel _) (plainProg_cons_loc rfl (hth _)))

private theorem plainProg_loopC_loc {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {body : ℕ → List (RAMInstr numRegs)} (hb : ∀ o', PlainProg (body o')) :
    PlainProg (Computational.Proofs.WordRAM.Native.Code.loopC cnd o body) := by
  unfold Computational.Proofs.WordRAM.Native.Code.loopC
  exact plainProg_cons_loc rfl (plainProg_app_loc (hb _) rfl)

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.SerI.wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih =>
    unfold Computational.Proofs.WordRAM.Native.SerI.wrConstSeq
    cases b <;> exact plainProg_app_loc rfl (ih _)

private theorem plainProg_navCode_loc : ∀ π : List Bool, PlainProg (navCode π)
  | [] => rfl
  | false :: tl => plainProg_app_loc rfl (plainProg_navCode_loc tl)
  | true :: tl => plainProg_app_loc rfl (plainProg_navCode_loc tl)

private theorem plainProg_noTblSer {S₀ : Sig} [ReductionDsl.SigCodec S₀] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (ht : t.NoTbl) (π : List Bool) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblSer
        (w := w) h13 t ht π).code o)
  | .base _, _, π, _ => plainProg_app_loc (plainProg_navCode_loc π) (plainProg_cons_loc rfl rfl)
  | .unit, _, _, _ => rfl
  | .bool, _, π, _ => plainProg_app_loc (plainProg_navCode_loc π) (plainProg_cons_loc rfl rfl)
  | .nat, _, π, _ => plainProg_app_loc (plainProg_navCode_loc π) (plainProg_cons_loc rfl rfl)
  | .opt t, ht, π, _ =>
      plainProg_app_loc (plainProg_navCode_loc π) (plainProg_iteC_loc
        (fun _ => plainProg_app_loc rfl (plainProg_noTblSer h13 t ht (π ++ [false]) _))
        (fun _ => rfl))
  | .prod t u, ht, π, o =>
      plainProg_app_loc (plainProg_noTblSer h13 t ht.1 (π ++ [false]) o)
        (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _)
  | .sum t u, ht, π, _ =>
      plainProg_app_loc (plainProg_navCode_loc π) (plainProg_cons_loc rfl (plainProg_iteC_loc
        (fun _ => plainProg_app_loc rfl (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _))
        (fun _ => plainProg_app_loc rfl (plainProg_noTblSer h13 t ht.1 (π ++ [true]) _))))
  | .list t, ht, π, _ =>
      plainProg_app_loc (plainProg_navCode_loc π)
        (plainProg_app_loc rfl (plainProg_app_loc
          (plainProg_loopC_loc fun _ => plainProg_app_loc rfl (plainProg_app_loc rfl
            (plainProg_app_loc (plainProg_noTblSer h13 t ht [] _) rfl)))
          (plainProg_app_loc rfl rfl)))
  | .tbl _, ht, _, _ => ht.elim

private theorem plainProg_revDhPhase_body {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (FB nDh : ℕ) (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0 : ∀ o, PlainProg (S0.code o)) :
    let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
    let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
      (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
    let oSuf := 6 + body.length
    let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
    PlainProg (pre ++ body ++ suf) := by
  intro pre body oSuf suf
  have hPre : PlainProg pre := by
    dsimp only [pre, stStoreCode]; rfl
  have hBody : PlainProg body :=
    plainGen_compileExpr w (loopBase (atomicPureOps ℓ Pt)) (plainExt_loopBase _)
      (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  have hLoadSt : PlainProg ([.load regSt regFp] ++ finLoadCode 2) := rfl
  have hNatSuf : PlainProg (natSerSufS 0 S0 (oSuf + 4)) := by
    unfold natSerSufS Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nwSerCodeS
    exact plainProg_app_loc rfl (plainProg_app_loc rfl (plainProg_app_loc (hS0 _) rfl))
  exact plainProg_app_loc (plainProg_app_loc hPre hBody) (plainProg_app_loc hLoadSt hNatSuf)

private theorem revDhPhaseProg_static_gen (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193)
    (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0_len : S0.len ≤ 665)
    (hS0_plain : ∀ o, PlainProg (S0.code o))
    (hS0_sp : ∀ o, o + S0.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (S0.code o)) :
    let p := revDhPhaseProg S ℓ w Pt FB nDh S0
    p.length ≤ 2000 ∧
    QFree p ∧
    (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧
    ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 := by
  intro p
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w (loopBase (atomicPureOps ℓ Pt))
    (extractDhSecretsSumClampedE S ℓ Pt nDh) [0, 1] 2 6
  let oSuf := 6 + body.length
  let suf := [.load regSt regFp] ++ finLoadCode 2 ++ natSerSufS 0 S0 (oSuf + 4)
  have hp_eq : p = (pre ++ body ++ suf) ++ [.halt regOut regLen] := rfl
  obtain ⟨hBLen_le, hBReq_le, hBLitW_le⟩ := extractDhSecretsSumClampedE_len_req_litW S ℓ Pt nDh
  have hGenW := compileExpr_genW (N := 2 ^ 20) (w := w) (loopBase (atomicPureOps ℓ Pt))
    (by decide) (by omega) (loopBase_extW (atomicPureOps ℓ Pt) (by decide))
    (extractDhSecretsSumClampedE S ℓ Pt nDh)
  have hBodyW := hGenW [0, 1] 2 6 (by simp) (by omega) (by omega)
  have hBodyLen : body.length = exprLen (loopBase (atomicPureOps ℓ Pt))
      (extractDhSecretsSumClampedE S ℓ Pt nDh) := hBodyW.1
  have hPreL : pre.length = 6 := rfl
  have hLoad4 : ([RAMInstr.load regSt regFp] ++ finLoadCode 2).length = 4 := rfl
  have hSufL : suf.length = 4 + (13 + S0.len) := by
    dsimp only [suf]
    rw [List.length_append, hLoad4, natSerSufS_length]
  have hLen : p.length ≤ 2000 := by
    rw [hp_eq]
    simp only [List.length_append, List.length_singleton, hPreL, hBodyLen, hSufL]
    omega
  have hPlain : PlainProg (pre ++ body ++ suf) := plainProg_revDhPhase_body FB nDh S0 hS0_plain
  have hQF : QFree p := by
    rw [hp_eq]
    intro i hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact qfree_of_plainProg hPlain i h1
    · simp at h2; subst h2; rfl
  have hQS : (advQuerySitesAux 0 p).length = 0 := advQuerySites_zero_of_qfree hQF 0
  have hHS : (advHaltSitesAux 0 p).length = 1 := by
    rw [hp_eq, advHaltSites_append, advHaltSites_zero_of_plainProg hPlain 0]
    rfl
  have hBits : ramProgramBits p ≤ 1300000 := by
    have hPreWS : wideSum (2 ^ 20) pre ≤ 2 * bits FB + 2 := by
      have hnb := Computational.Proofs.WordRAM.Compile.DescBits.natFieldBits_le_bits FB
      have hPre1 : wideSum (2 ^ 20) [.const regX 0] = 0 := by decide
      have hPre2 : wideSum (2 ^ 20) (stStoreCode FB) =
          if max 1 FB ≤ 2 ^ 20 then 0 else _root_.MainSecurity.natFieldBits (max 1 FB) := by
        have hEq : stStoreCode FB = [.const regFp FB] ++
            [.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX] := rfl
        have hTail : wideSum (2 ^ 20)
            ([.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX] :
              RAMProgram numRegs) = 0 := by decide
        rw [hEq, Computational.Proofs.WordRAM.Compile.CodeSize.wideSum_append, hTail, Nat.add_zero]
        rfl
      dsimp only [pre]
      rw [Computational.Proofs.WordRAM.Compile.CodeSize.wideSum_append, hPre1, hPre2, Nat.zero_add]
      split_ifs with hle
      · omega
      · have hmx : max 1 FB = FB := by omega
        rw [hmx]; exact hnb
    have hFB_bits : bits FB ≤ 194 := by
      unfold bits
      by_cases h0 : FB = 0
      · subst h0; decide
      · have hlt : Nat.log 2 FB < 193 := Nat.log_lt_of_lt_pow h0 hFB
        omega
    have hnDh_bits : bits nDh ≤ 194 := by
      unfold bits
      by_cases h0 : nDh = 0
      · subst h0; decide
      · have hlt : Nat.log 2 nDh < 193 := Nat.log_lt_of_lt_pow h0 hnDh
        omega
    have hoSuf_le : oSuf + 4 + 8 + S0.len ≤ 2 ^ 20 := by
      dsimp only [oSuf]; rw [hBodyLen]; omega
    have hSufSP : SmallP (2 ^ 20) suf := by
      dsimp only [suf]
      rw [smallP_append]
      refine ⟨by dsimp only [finLoadCode]; simp [SmallP, SmallF], ?_⟩
      exact sp_natSerSufS 0 S0 (oSuf + 4) (by decide) (by omega) (by decide)
        (hS0_sp (oSuf + 4 + 8) hoSuf_le)
    have hHaltSP : SmallP (2 ^ 20) ([.halt regOut regLen] : RAMProgram numRegs) := by
      simp [SmallP, SmallF]
    have hWS_tot : wideSum (2 ^ 20) p ≤ 3200 := by
      rw [hp_eq]
      simp only [Computational.Proofs.WordRAM.Compile.CodeSize.wideSum_append,
        wideSum_of_smallP (by decide : 15 ≤ 2 ^ 20) hSufSP,
        wideSum_of_smallP (by decide : 15 ≤ 2 ^ 20) hHaltSP]
      have hBW : wideSum (2 ^ 20) body ≤ exprLitW (extractDhSecretsSumClampedE S ℓ Pt nDh) := hBodyW.2
      clear * - hPreWS hFB_bits hnDh_bits hBLitW_le hBW
      omega
    have hRP := ramProgramBits_le_wide (2 ^ 20) p
    have hPLen2 : p.length + numRegs + 2 ^ 20 ≤ 2 ^ 21 - 1 := by
      have : numRegs = 16 := rfl
      clear * - hLen this
      omega
    have hBitsM : bits (p.length + numRegs + 2 ^ 20) ≤ 21 := by
      have h1 : bits (p.length + numRegs + 2 ^ 20) ≤ bits (2 ^ 21 - 1) := bits_mono hPLen2
      have h2 : bits (2 ^ 21 - 1) = 21 := by decide
      omega
    have hMul : 28 * (p.length + 2) * bits (p.length + numRegs + 2 ^ 20) ≤ 28 * 2002 * 21 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 28 (by clear * - hLen; omega)) hBitsM
    clear * - hRP hMul hWS_tot
    omega
  have hReloc : relocPhaseBitsTight p ≤ 2300000 := by
    unfold relocPhaseBitsTight
    rw [hQS, hHS]
    clear * - hLen hBits
    omega
  exact ⟨hLen, hQF, hQS, hHS, hBits, hReloc⟩

theorem revDhPostProg_static (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193) :
    let p := revDhPostProg S ℓ w Pt FB nDh
    p.length ≤ 2000 ∧
    QFree p ∧
    (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧
    ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 := by
  refine revDhPhaseProg_static_gen S ℓ w Pt FB nDh hw hFB hnDh (revDhPostSer ℓ w Pt)
    ((revDhPostSer_len_le ℓ w Pt).trans (by decide)) ?_ (fun o ho => sp_dhSecretsArmS (by decide) o ho)
  intro o
  dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
  exact plainProg_app_loc (plainProg_wrConstSeq regLen _ o)
    (plainProg_noTblSer regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ [] _)

theorem revDhPreProg_static (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (FB nDh : ℕ) (hw : w ≤ 192) (hFB : FB < 2 ^ 193) (hnDh : nDh < 2 ^ 193) :
    let p := revDhPreProg S ℓ w Pt FB nDh
    p.length ≤ 2000 ∧
    QFree p ∧
    (advQuerySitesAux 0 p).length = 0 ∧
    (advHaltSitesAux 0 p).length = 1 ∧
    ramProgramBits p ≤ 1300000 ∧
    relocPhaseBitsTight p ≤ 2300000 := by
  refine revDhPhaseProg_static_gen S ℓ w Pt FB nDh hw hFB hnDh (revDhPreSer ℓ w Pt)
    (revDhPreSer_len_le ℓ w Pt) ?_ ?_
  · intro o
    dsimp only [revDhPreSer, dhSecretsArmS, nsersPrefixed]
    exact plainProg_app_loc (plainProg_wrConstSeq regLen [false] o)
      (plainProg_app_loc (plainProg_wrConstSeq regLen _ _)
        (plainProg_noTblSer regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
          ⟨trivial, trivial, trivial, trivial⟩ [] _))
  · intro o ho
    dsimp only [revDhPreSer, nsersPrefixed] at ho ⊢
    rw [smallP_append]
    exact ⟨sp_wrConstSeq regLen [false] o (by omega),
      sp_dhSecretsArmS (by decide) _ (by omega)⟩

end Programs

/-! ## §4. Unified Deterministic Zero-Query Execution Specs -/

section Execution

private theorem ramMPrimCountAt_of_qfree {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (hqf : QFree p) :
    ∀ fuel c, ramMPrimCountAt spec w p T ansW fuel 0 c
  | 0, _ => trivial
  | fuel + 1, c => by
    intro st _
    cases st with
    | fault => trivial
    | halt _ _ => trivial
    | next c' =>
      cases hpc : p[c.pc]? with
      | none => exact ramMPrimCountAt_of_qfree spec hqf fuel c'
      | some instr =>
        have hi : isQuery instr = false := hqf instr (List.mem_of_getElem? hpc)
        cases instr with
        | query _ _ _ _ => simp [isQuery] at hi
        | _ => exact ramMPrimCountAt_of_qfree spec hqf fuel c'

private theorem ramMPrimWordsAt_of_qfree {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (hqf : QFree p) :
    ∀ fuel c, ramMPrimWordsAt spec w p T ansW fuel 0 c
  | 0, _ => trivial
  | fuel + 1, c => by
    intro st _
    cases st with
    | fault => trivial
    | halt _ _ => trivial
    | next c' =>
      cases hpc : p[c.pc]? with
      | none => exact ramMPrimWordsAt_of_qfree spec hqf fuel c'
      | some instr =>
        have hi : isQuery instr = false := hqf instr (List.mem_of_getElem? hpc)
        cases instr with
        | query _ _ _ _ => simp [isQuery] at hi
        | _ => exact ramMPrimWordsAt_of_qfree spec hqf fuel c'

private theorem ramCanonQueriesWhere_of_qfree {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (qBufOK : ℕ → List Bool → Prop) (hqf : QFree p) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBufOK p T ansW fuel c
  | 0, _ => trivial
  | fuel + 1, c => by
    refine ⟨?_, fun st _ => ?_⟩
    · cases hpc : p[c.pc]? with
      | none => trivial
      | some instr =>
        have hi : isQuery instr = false := hqf instr (List.mem_of_getElem? hpc)
        cases instr with
        | query _ _ _ _ => simp [isQuery] at hi
        | _ => trivial
    · cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' => exact ramCanonQueriesWhere_of_qfree spec qBufOK hqf fuel c'

private theorem natSerHaltS_spec_regOut_loc {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) tSH'
        (fun c => pure (some (gH c))) := by
  have hpre : BlockAt p o
      (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode (extra + stk)) :=
    hblk.left
  have hserB : BlockAt p (o + 3)
      (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nwSerCodeS S0 regX (o + 3)) :=
    Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_cons_right hblk (by simp)
  let OutS : ℕ → List ℕ → St.denote → Prop :=
    fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (3 + (5 + S0.len + 5))
        (fun c => ∃ hpv : ℕ × { v : St.denote // Pser v },
          c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c)
        (fun c c' => ∀ hpv : ℕ × { v : St.denote // Pser v },
          (c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c) →
          SerHaltPost w tS Out hpv.2.1 c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) (3 + tS)
        (fun c => pure (some (g c))) := by
    refine Computational.Proofs.WordRAM.Compile.Phase.blockSpec_choose (spec := spec)
      (V := ℕ × { v : St.denote // Pser v }) (fun ⟨hp0, ⟨v, hvP⟩⟩ => ?_)
    have htv : extra + stk + (5 + S0.time v + 5) ≤ tS := htS v hvP
    have hFOK := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nwSer_serFSOK_of
      (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (hp0 + extra) regX
      (Keep := Computational.Proofs.WordRAM.Native.SerI.SerKeepN regLen)
      (tS := fun u => 5 + S0.time u + 5) (Out := OutS)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    obtain ⟨gS, hS⟩ := hFOK
    have h1 := straight_spec (spec := spec) w M p
      (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode (extra + stk)) o hpre
    have h1' : BlockSpec (spec := spec) w M p o 3
        (fun c => c.data.regs regHp = hp0 ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => c' = execs
          (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode (extra + stk)) c)
        3 (fun c => pure (some (execs
          (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode (extra + stk)) c))) :=
      block_mono h1 (fun c _ ⟨_, _, _, hH, hF⟩ =>
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode_safe w
          (extra + stk) c (fits_mono hF (by omega)) (fits_mono hF (by omega)))
        (fun _ _ _ _ _ h => h) le_rfl
    have hS' := block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h)
      (show 5 + S0.time v + 5 ≤ tS by omega)
    have h12 := det_seq h1' hS' (by
      rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, -, -, -, e6, e7⟩ :=
        Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode_exec (extra + stk) c
      refine ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; omega, ?_⟩
      dsimp only; rw [e2]; exact fits_mono hF (by omega))
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨hhp0, -, -, hH, hF⟩ - ⟨-, -, hP⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ :=
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode_exec (extra + stk) c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hW1, hBelow, -, hHp, -, hKeep⟩ := hP
    dsimp only at hwsL
    have hFp := hKeep regFp ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hOutR := hKeep regOut ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hSt := hKeep regSt ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hwf : wordsFor w (S0.bits v).length = (packBits w (S0.bits v)).length :=
      (packBits_length hw (S0.bits v)).symm
    have hwf_le := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w (S0.bits v).length
    have hbt_le := S0.bits_le_time v
    have hmW : c''.data.mem =
        MainSecurity.writeWords c''.data.mem
          ((execs (Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.serPreOffCode (extra + stk)) c).data.regs regC)
          (packBits w (S0.bits v)) :=
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.mem_eq_writeWords_self hW1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOutR, e1, ← e2, hmW,
        Computational.Proofs.WordRAM.Native.PqPhaseCodec.unpackWords_writeWords_packBits hw]
      exact hOut v hvP
    · rw [hOutR, e1, hlenR, hwf]; exact fits_mono hF (by omega)
    · rw [hHp, e3]
    · rw [hFp, e4]
    · rw [hSt, e5]
    · intro a ha; rw [hBelow a (by rw [e2]; omega), e7]
    · rw [hlenR, hwf]; omega
    · rw [hOutR, e1, hlenR]; omega
  refine ⟨3 + tS, tS, g, by omega, ?_⟩
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ _ _ hp v hvP hSH => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

set_option maxHeartbeats 600000 in
/-- **Unified deterministic execution certificate for `revDhPhaseProg`:**
for any `S0 : NSerS` (specialized to `revDhPreSer` or `revDhPostSer`), proves:
1. exact deterministic `evalRAMPhase = pure (S0.bits v, snap')` (zero oracle queries, zero faults),
2. `InvN ... k snap' s` (`k + 1 → k` step-down, preserving `regSt` and memory `< regHp`),
3. `∀ a ∈ snap'.touched, a < S_R`,
4. `RAMPhaseHaltsStepAt` with `Q = 0`, `RAMPhaseMPrimCountAt 0`, `RAMPhaseMPrimWordsAt 0`, and
   `RAMPhaseCanonQueriesWhere` at any `qBufOK`. -/
private theorem revDhPhaseProg_exec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w)
    (FB HB Δ Q S_R nDh tS fuel : ℕ)
    (S0 : NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) [])
    (hS0_t : NSerST S0)
    (hS0_plain : ∀ o, PlainProg (S0.code o))
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    {bs : List Bool}
    (hk : k < Q)
    (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs)
    (hLay : LayoutOK FB HB 2 60)
    (hFitsSR : Fits w S_R)
    (hnDhFit : Fits w nDh)
    (hBodyDelta : 35 * (28 * nDh + 200) ≤ Δ)
    (hHmaxSR : Hmax HB Δ Q + tS ≤ S_R)
    (htS_le : 3 + (5 + S0.time (extractDhSecretsVal S ℓ Pt nDh s) + 5) ≤ tS)
    (hFuel : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * tS) + 1 ≤ fuel) :
    let p := revDhPhaseProg S ℓ w Pt FB nDh S0
    let out := S0.bits (extractDhSecretsVal S ℓ Pt nDh s)
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (out, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs := by
  intro p out
  have hw0 : 0 < w := by have := hWin.1; omega
  have hw192 : w ≤ 192 := hWin.2
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  let e_dh := extractDhSecretsSumClampedE S ℓ Pt nDh
  let E := loopBase (atomicPureOps ℓ Pt)
  let pre : RAMProgram numRegs := [.const regX 0] ++ stStoreCode FB
  let body := compileExpr w E e_dh [0, 1] 2 6
  let oSuf := 6 + body.length
  let loadStFin : RAMProgram numRegs := [.load regSt regFp] ++ finLoadCode 2
  let suf := loadStFin ++ natSerSufS 0 S0 (oSuf + 4)
  let ρ : Env (RevDhCtx S ℓ Pt) := .cons s (.cons () .nil)
  let v_dh := extractDhSecretsVal S ℓ Pt nDh s
  have hp_eq : p = pre ++ body ++ suf ++ [.halt regOut regLen] := rfl
  have hPreLen : pre.length = 6 := rfl
  have hLoadStLen : loadStFin.length = 4 := rfl
  have hSufLen : suf.length = 4 + (13 + S0.len) := by
    dsimp only [suf]
    rw [List.length_append, hLoadStLen, natSerSufS_length]
  have hQF_p : QFree p := by
    rw [hp_eq]
    intro i hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact qfree_of_plainProg (plainProg_revDhPhase_body FB nDh S0 hS0_plain) i h1
    · simp at h2; subst h2; rfl
  -- BlockAt witnesses
  have hBlkPre : BlockAt p 0 pre := by
    have h0 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body ++ suf) :=
      BlockAt.left (Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_whole _)
    have h1 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body) :=
      BlockAt.left h0
    exact BlockAt.left h1
  have hBlkBody : BlockAt p 6 body := by
    have h0 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body ++ suf) :=
      BlockAt.left (Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_whole _)
    have h1 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body) :=
      BlockAt.left h0
    have h2 : BlockAt p (0 + pre.length) body := BlockAt.right h1
    simpa only [Nat.zero_add, hPreLen] using h2
  have hBlkSuf : BlockAt p oSuf suf := by
    have h0 : BlockAt (pre ++ body ++ suf ++ [.halt regOut regLen]) 0 (pre ++ body ++ suf) :=
      BlockAt.left (Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_whole _)
    have h2 : BlockAt p (0 + (pre ++ body).length) suf := BlockAt.right h0
    have hL : 0 + (pre ++ body).length = oSuf := by rw [Nat.zero_add, List.length_append, hPreLen]
    simpa only [hL] using h2
  have hBlkLoadSt : BlockAt p oSuf loadStFin := BlockAt.left hBlkSuf
  have hBlkSer : BlockAt p (oSuf + 4) (natSerSufS 0 S0 (oSuf + 4)) := by
    have h3 : BlockAt p (oSuf + loadStFin.length) (natSerSufS 0 S0 (oSuf + 4)) :=
      BlockAt.right hBlkSuf
    simpa only [hLoadStLen] using h3
  have hHaltAt : p[oSuf + suf.length]? = some (.halt regOut regLen) := by
    rw [hp_eq]
    have hLenPref : (pre ++ body ++ suf).length = oSuf + suf.length := by
      rw [List.length_append, List.length_append, hPreLen]
    rw [List.getElem?_append_right (by omega), hLenPref, Nat.sub_self]
    rfl
  -- Geometry & Fits inequalities
  have hHBSR : HB ≤ S_R := by
    have : HB ≤ Hmax HB Δ Q := by unfold Hmax; omega
    omega
  have hHB_fit : Fits w HB := fits_mono hFitsSR hHBSR
  have hFB1_fit : Fits w (FB + 1) := fits_mono hHB_fit (by have := hLay.2.2; omega)
  have hFB2_fit : Fits w (FB + 2) := fits_mono hHB_fit (by have := hLay.2.2; omega)
  have hLoad : ramLoad w snap bs = some (loadCfg w snap bs) := ramLoad_eq w HB snap bs hIn hHB_fit
  let c0 := loadCfg w snap bs
  have hc0_pc : c0.pc = 0 := rfl
  have hc0_time : c0.time = 0 := rfl
  have hc0_q : c0.queries = 0 := rfl
  have hc0_tch : ∀ a ∈ c0.touched, a < S_R :=
    ramLoad_touched_lt hLoad hMem (le_trans hIn.2 hHBSR)
  have hHp_lo : HB ≤ c0.data.regs regHp := hInv.1
  have hHp_hi : c0.data.regs regHp ≤ HB + (Q - (k + 1) + 1) * Δ := hInv.2.1
  have hHp_next : c0.data.regs regHp + Δ ≤ HB + (Q - k + 1) * Δ := by
    have hSub : Q - (k + 1) + 1 + 1 = Q - k + 1 := by omega
    calc c0.data.regs regHp + Δ ≤ HB + (Q - (k + 1) + 1) * Δ + Δ := Nat.add_le_add_right hHp_hi Δ
      _ = HB + ((Q - (k + 1) + 1) * Δ + Δ) := Nat.add_assoc _ _ _
      _ = HB + (Q - (k + 1) + 1 + 1) * Δ := by rw [← Nat.succ_mul]
      _ = HB + (Q - k + 1) * Δ := by rw [hSub]
  have hHp_hmax : HB + (Q - k + 1) * Δ ≤ Hmax HB Δ Q := by
    unfold Hmax
    exact Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by omega)) HB
  -- 1. Prefix `[0, 6)`: `[.const regX 0] ++ stStoreCode FB`
  have hPreSafe : SafeAll w pre c0 := by
    dsimp only [pre]
    refine ⟨fits_mono hFitsSR (Nat.zero_le _), ?_⟩
    exact stStoreCode_safe w FB _ hFB1_fit
  have hPreSpec := straight_spec (spec := spec) w RAMMacros.none p pre 0 hBlkPre
  let c1 := execs pre c0
  have hPreRun : runIn (spec := spec) w RAMMacros.none p 0 6 (c0.time + 6) c0 = pure (some c1) := by
    have h := hPreSpec.run c0 ⟨hc0_pc, hPreSafe⟩ (c0.time + 6) le_rfl
    simpa only [hPreLen, Nat.zero_add, c1] using h
  have hc1_post := (hPreSpec.post c0 ⟨hc0_pc, hPreSafe⟩ c1 (by simp [c1])).1
  have hc1_time : c1.time ≤ 6 := by
    have := (hPreSpec.post c0 ⟨hc0_pc, hPreSafe⟩ c1 (by simp [c1])).2
    omega
  have hc1_pc : c1.pc = 6 := by simpa only [hPreLen, Nat.zero_add] using hc1_post.1
  have hc1_q : c1.queries = 0 := by
    dsimp only [c1, pre, stStoreCode, execs, exec]; exact hc0_q
  have hc1_exec : c1.data.regs regFp = FB ∧ c1.data.regs regHp = c0.data.regs regHp ∧
      c1.data.regs regSt = c0.data.regs regSt ∧
      c1.data.mem = Function.update (Function.update c0.data.mem FB (c0.data.regs regSt))
        (FB + 1) 0 := by
    have hStep1 : execs pre c0 = execs (stStoreCode FB) (exec (.const regX 0) c0) := rfl
    have hs := stStoreCode_exec FB (exec (.const regX 0) c0)
    have hx : (exec (.const regX 0) c0).data.regs regX = 0 := by
      simp [exec, MainSecurity.RAMData.set, Function.update]
    have hhp : (exec (.const regX 0) c0).data.regs regHp = c0.data.regs regHp := by
      simp [exec, MainSecurity.RAMData.set, Function.update, regX, regHp]
    have hst : (exec (.const regX 0) c0).data.regs regSt = c0.data.regs regSt := by
      simp [exec, MainSecurity.RAMData.set, Function.update, regX, regSt]
    have hmem : (exec (.const regX 0) c0).data.mem = c0.data.mem := rfl
    dsimp only [c1]
    rw [hStep1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hx, hhp, hst, hmem]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hc1_tch : ∀ a ∈ c1.touched, a < S_R := by
    have hT0 : TouchedBelow S_R c0 (exec (.const regX 0) c0) := TouchedBelow.of_eq rfl
    have hT1 : TouchedBelow S_R (exec (.const regX 0) c0) c1 :=
      execs_touchedBelow (stStoreCode_instrsTouchedBelow FB S_R _ (by
        have := hLay.2.2; omega))
    exact (hT0.trans hT1).mem_lt hc0_tch
  have hRepr_c0 : Repr w (aEnc ℓ Pt) HB (c0.data.regs regHp) c0.data.mem
      (PrefixExecSigmaTy S ℓ Pt) s (c0.data.regs regSt) := by
    refine Repr_transfer w (aEnc ℓ Pt) (fun a ha _ => ?_) le_rfl (PrefixExecSigmaTy S ℓ Pt) s _ hInv.2.2
    exact writeWords_input_ge snap.data.mem bs w a (le_trans hIn.2 ha)
  have hRepr_c1 : Repr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem
      (PrefixExecSigmaTy S ℓ Pt) s (c1.data.regs regSt) := by
    rw [hc1_exec.2.1, hc1_exec.2.2.1, hc1_exec.2.2.2]
    exact Repr_update w (aEnc ℓ Pt) (Or.inl (by have := hLay.2.2; omega)) _ _ _
      (Repr_update w (aEnc ℓ Pt) (Or.inl (by have := hLay.2.2; omega)) _ _ _ hRepr_c0)
  have hValFits_s : ValFitsW w (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) s :=
    Repr_valFitsW w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (PrefixExecSigmaTy S ℓ Pt) s _ hRepr_c1
  -- 2. Body `[6, oSuf)`: `compileExpr w E e_dh [0, 1] 2 6`
  have hGenOKT := compileExpr_okOnT (w := w) (B := 35) (M := RAMMacros.none)
    (enc := @sEnc (atomicSig ℓ Pt) _) E (loopBase_extOKOnT (by decide)) (by decide) hw35
    e_dh (extractDhSecretsSumClampedE_exprOps S ℓ Pt nDh)
  obtain ⟨hBLen_gen, timeE, htimeE_le, hExprOKT_fn⟩ := hGenOKT
  have hBReq := (extractDhSecretsSumClampedE_len_req_litW S ℓ Pt nDh).2.1
  have hExprOKT := hExprOKT_fn p [0, 1] 2 60 6 hBReq hBlkBody
  rw [sEnc_eq_aEnc ℓ Pt] at hExprOKT
  have hTimeE_bound : timeE ρ ≤ 35 * (28 * nDh + 200) := by
    have h1 := htimeE_le ρ
    have h2 : exprExtra E e_dh ρ = 0 := extractDhSecretsSumClampedE_exprExtra S ℓ Pt nDh ρ
    have h3 : e_dh.cost ≤ 28 * nDh + 200 := extractDhSecretsSumClampedE_cost_le S ℓ Pt nDh
    omega
  obtain ⟨gE, hBodySpec⟩ := hExprOKT.1 ρ HB (spec := spec)
  have hBodyTch := hExprOKT.2 ρ HB (spec := spec)
  have hFramePre : FramePre w (aEnc ℓ Pt) ρ [0, 1] HB 2 60 (timeE ρ) c1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, trivial⟩
      · rw [hc1_exec.1, Nat.add_zero, hc1_exec.2.2.2, Function.update_of_ne (by omega),
          Function.update_self, ← hc1_exec.2.2.1]
        exact hRepr_c1
      · rw [hc1_exec.1, hc1_exec.2.2.2, Function.update_self]
        rfl
    · intro i hi; simp at hi; omega
    · exact hLay.2.1
    · rw [hc1_exec.1]; exact hLay.2.2
    · rw [hc1_exec.2.1]; exact hHp_lo
    · rw [hc1_exec.2.1]; exact fits_mono hFitsSR (by omega)
    · exact ⟨hValFits_s, trivial, trivial⟩
  have hBodyPre1 : FramePre w (aEnc ℓ Pt) ρ [0, 1] HB 2 60 (timeE ρ) c1 ∧
      exprFitsW w (aEnc ℓ Pt) e_dh ρ :=
    ⟨hFramePre, extractDhSecretsSumClampedE_exprFitsW S ℓ Pt w nDh hnDhFit ρ⟩
  let c2 := gE c1
  have hBodyRun : runIn (spec := spec) w RAMMacros.none p 6 oSuf (c1.time + timeE ρ) c1 =
      pure (some c2) := by
    have h := hBodySpec.run c1 ⟨hc1_pc, hBodyPre1⟩ (c1.time + timeE ρ) le_rfl
    have hL : exprLen E e_dh = body.length := (hBLen_gen [0, 1] 2 6).symm
    simpa only [oSuf, hL, c2] using h
  have hc2_full := hBodySpec.post c1 ⟨hc1_pc, hBodyPre1⟩ c2 (by simp [c2])
  have hc2_pc : c2.pc = oSuf := by
    have hL : exprLen E e_dh = body.length := (hBLen_gen [0, 1] 2 6).symm
    simpa only [oSuf, hL] using hc2_full.1.1
  have hc2_time : c2.time ≤ c1.time + timeE ρ := hc2_full.2
  have hc2_q : c2.queries = 0 := hc2_full.1.2.2.1.trans hc1_q
  have hc2_disc : FrameDiscipline w (aEnc ℓ Pt) (dhSecretsT (ℓ := ℓ) (Pt := Pt)) HB 2 60
      (timeE ρ) c1 v_dh c2 := hc2_full.1.2.2.2
  have hc2_tch : ∀ a ∈ c2.touched, a < S_R := by
    have hT := hBodyTch (c1.time + timeE ρ) c1 c2 ⟨hc1_pc, hBodyPre1⟩ (by
      have hL : exprLen E e_dh = body.length := (hBLen_gen [0, 1] 2 6).symm
      rw [show 6 + exprLen E e_dh = oSuf by omega, hBodyRun]; simp)
    refine (hT.mono ?_).mem_lt hc1_tch
    dsimp only; rw [hc1_exec.2.1]; omega
  -- `c2` preserves `mem[FB] = snap.data.regs regSt` and all heap in `[HB, c0.hp)`!
  have hc2_memFB : c2.data.mem FB = c0.data.regs regSt := by
    have hPres := hc2_disc.2.2.2.2 FB (by rw [hc1_exec.2.1]; have := hLay.2.2; omega)
      (Or.inl (by rw [hc1_exec.1]; omega))
    rw [hPres, hc1_exec.2.2.2, Function.update_of_ne (by omega), Function.update_self]
  have hc2_memBelow : ∀ a, HB ≤ a → a < c0.data.regs regHp → c2.data.mem a = c0.data.mem a := by
    intro a ha1 ha2
    have hPres := hc2_disc.2.2.2.2 a (by rw [hc1_exec.2.1]; exact ha2)
      (Or.inr (by rw [hc1_exec.1]; have := hLay.2.2; omega))
    rw [hPres, hc1_exec.2.2.2, Function.update_of_ne (by have := hLay.2.2; omega),
      Function.update_of_ne (by have := hLay.2.2; omega)]
  -- 3. `[.load regSt regFp] ++ finLoadCode 2` `[oSuf, oSuf + 4)`
  let c2a := exec (.load regSt regFp) c2
  have hc2a_fp : c2a.data.regs regFp = FB := by
    change (c2.data.set regSt (c2.data.mem (c2.data.regs regFp))).regs regFp = FB
    simp only [MainSecurity.RAMData.set, Function.update_of_ne (by decide : regFp ≠ regSt),
      hc2_disc.1, hc1_exec.1]
  have hc2a_st : c2a.data.regs regSt = c0.data.regs regSt := by
    change (c2.data.set regSt (c2.data.mem (c2.data.regs regFp))).regs regSt = c0.data.regs regSt
    simp only [MainSecurity.RAMData.set, Function.update_self, hc2_disc.1, hc1_exec.1, hc2_memFB]
  have hc2a_hp : c2a.data.regs regHp = c2.data.regs regHp := by
    change (c2.data.set regSt (c2.data.mem (c2.data.regs regFp))).regs regHp = c2.data.regs regHp
    simp only [MainSecurity.RAMData.set, Function.update_of_ne (by decide : regHp ≠ regSt)]
  have hc2a_mem : c2a.data.mem = c2.data.mem := rfl
  have hLoadStSafe : SafeAll w loadStFin c2 := by
    dsimp only [loadStFin]
    refine ⟨trivial, ?_⟩
    exact finLoadCode_safe w 2 c2a (fits_mono hHB_fit (by have := hLay.2.2; omega))
      (by rw [hc2a_fp]; exact hFB2_fit)
  have hLoadStSpec := straight_spec (spec := spec) w RAMMacros.none p loadStFin oSuf hBlkLoadSt
  let c3 := execs loadStFin c2
  have hLoadStRun : runIn (spec := spec) w RAMMacros.none p oSuf (oSuf + 4) (c2.time + 4) c2 =
      pure (some c3) := by
    have h := hLoadStSpec.run c2 ⟨hc2_pc, hLoadStSafe⟩ (c2.time + 4) le_rfl
    simpa only [hLoadStLen, c3] using h
  have hc3_pc : c3.pc = oSuf + 4 := by
    have h := (hLoadStSpec.post c2 ⟨hc2_pc, hLoadStSafe⟩ c3 (by simp [c3])).1.1
    simpa only [hLoadStLen] using h
  have hc3_time : c3.time ≤ c2.time + 4 :=
    (hLoadStSpec.post c2 ⟨hc2_pc, hLoadStSafe⟩ c3 (by simp [c3])).2
  have hc3_q : c3.queries = 0 := by
    dsimp only [c3, loadStFin, finLoadCode, execs, exec]; exact hc2_q
  have hc3_step : c3 = execs (finLoadCode 2) c2a := rfl
  have hc3_exec := finLoadCode_exec 2 c2a
  have hc3_tch : ∀ a ∈ c3.touched, a < S_R := by
    have hT0 : TouchedBelow S_R c2 c2a := by
      intro a ha
      simp only [c2a, exec, Finset.mem_sdiff, Finset.mem_insert] at ha
      rcases ha.1 with rfl | hmem2
      · rw [hc2_disc.1, hc1_exec.1]; have := hLay.2.2; omega
      · exact absurd hmem2 ha.2
    have hT1 : TouchedBelow S_R c2a c3 :=
      execs_touchedBelow
        (finLoadCode_instrsTouchedBelow 2 S_R c2a (by rw [hc2a_fp]; have := hLay.2.2; omega))
    exact (hT0.trans hT1).mem_lt hc2_tch
  -- 4. `natSerSufS 0 S0 (oSuf + 4)` `[oSuf + 4, oSuf + suf.length)`
  have hHp_c3_lo : HB ≤ c3.data.regs regHp := by
    rw [hc3_step, hc3_exec.2.2.1, hc2a_hp]; exact le_trans hHp_lo (hc1_exec.2.1 ▸ hc2_disc.2.1)
  have hHp_c3_hi : c3.data.regs regHp ≤ HB + (Q - k + 1) * Δ := by
    rw [hc3_step, hc3_exec.2.2.1, hc2a_hp]
    have h1 := hc2_disc.2.2.1
    rw [hc1_exec.2.1] at h1
    omega
  have hHp_c3_hmax : c3.data.regs regHp ≤ Hmax HB Δ Q := hHp_c3_hi.trans hHp_hmax
  have hNatPre : NatSerHaltPreS w (aEnc ℓ Pt) 0 HB (Hmax HB Δ Q) tS
      (dhSecretsT (ℓ := ℓ) (Pt := Pt)) v_dh c3 := by
    refine ⟨?_, hHp_c3_lo, hHp_c3_hmax, fits_mono hFitsSR hHmaxSR⟩
    rw [hc3_step, hc3_exec.1, hc3_exec.2.2.1, Nat.add_zero, hc3_exec.2.2.2.2, hc2a_hp, hc2a_fp,
      hc2a_mem, ← hc1_exec.1]
    exact hc2_disc.2.2.2.1
  obtain ⟨tSH', hw', gH, hSumSer, hSerSpec⟩ :=
    natSerHaltS_spec_regOut_loc (spec := spec) hw0 RAMMacros.none (aEnc ℓ Pt) p (oSuf + 4) 0 3 HB
      (Hmax HB Δ Q) tS S0 (fun v => v = v_dh) (fun bs' _ => bs' = out)
      (fun v hv => by subst hv; omega) (fun v hv => by subst hv; rfl) hBlkSer
  have hSerTch := natSerSufS_touched (spec := spec) hw0 RAMMacros.none (aEnc ℓ Pt) p (oSuf + 4) 0 3
    HB (Hmax HB Δ Q) tS S0 hS0_t (fun v => v = v_dh) (fun v hv => by subst hv; omega) hBlkSer
  let c4 := gH c3
  have hL4 : oSuf + 4 + (natSerSufS 0 S0 (oSuf + 4)).length = oSuf + suf.length := by
    rw [hSufLen, natSerSufS_length]; omega
  have hSerRun : runIn (spec := spec) w RAMMacros.none p (oSuf + 4) (oSuf + suf.length)
      (c3.time + tSH') c3 = pure (some c4) := by
    have h := hSerSpec.run c3 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ (c3.time + tSH') le_rfl
    simpa only [hL4, c4] using h
  have hc4_full := hSerSpec.post c3 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ c4 (by simp [c4])
  have hc4_pc : c4.pc = oSuf + suf.length := by simpa only [hL4] using hc4_full.1.1
  have hc4_time : c4.time ≤ c3.time + tSH' := hc4_full.2
  obtain ⟨hc4_serPost, hc4_regOut_le⟩ := hc4_full.1.2 v_dh rfl hNatPre
  have hc4_q : c4.queries = 0 := by
    have hNQ := Computational.Proofs.WordRAM.Compile.MacroExtDet.noQ_of_block hBlkSer
      (qfree_natSerSufS 0 S0 (oSuf + 4))
    have h := Computational.Proofs.WordRAM.Compile.MacroExtDet.runIn_queries
      (spec := spec) (w := w) (M := RAMMacros.none) (p := p)
      (oSuf + 4) (oSuf + 4 + (natSerSufS 0 S0 (oSuf + 4)).length) (c3.time + tSH') hNQ c3 c4
      (by rw [hL4, hSerRun]; simp)
    exact h.trans hc3_q
  have hc4_tch : ∀ a ∈ c4.touched, a < S_R := by
    have hT := hSerTch (c3.time + tSH') c3 c4 ⟨hc3_pc, v_dh, rfl, hNatPre⟩ (by
      rw [hL4, hSerRun]; simp)
    exact (hT.mono (by dsimp only; omega)).mem_lt hc3_tch
  -- 5. Final `.halt regOut regLen` & whole-phase `ramRunPhase` equality!
  have hOutEq : haltOut w regOut regLen c4 = out := hc4_serPost.1
  have hOutFit : Fits w (c4.data.regs regOut + wordsFor w (c4.data.regs regLen)) := hc4_serPost.2.1
  have hOutW : wordsFor w (c4.data.regs regLen) ≤ hw' := hc4_serPost.2.2.2.2.2.2
  have hc4_halt_time : c4.time + 1 + wordsFor w (c4.data.regs regLen) ≤ fuel := by omega
  let cEnd : RAMCfg numRegs :=
    { c4 with
      time := c4.time + 1 + wordsFor w (c4.data.regs regLen)
      touched := c4.touched ∪ Finset.Ico (c4.data.regs regOut)
        (c4.data.regs regOut + wordsFor w (c4.data.regs regLen)) }
  have hcEnd_tch : ∀ a ∈ cEnd.touched, a < S_R := by
    intro a ha
    rcases Finset.mem_union.mp ha with h4 | hI
    · exact hc4_tch a h4
    · have hLt := (Finset.mem_Ico.mp hI).2
      omega
  have hcEnd_inv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k
      ⟨cEnd.data, cEnd.touched⟩ s := by
    have hHpEq : c4.data.regs regHp = c3.data.regs regHp := hc4_serPost.2.2.1
    have hStEq : c4.data.regs regSt = c0.data.regs regSt :=
      hc4_serPost.2.2.2.2.1.trans (by rw [hc3_step, hc3_exec.2.1, hc2a_st])
    refine ⟨by change HB ≤ c4.data.regs regHp; omega,
      by change c4.data.regs regHp ≤ HB + (Q - k + 1) * Δ; omega, ?_⟩
    change Repr w (aEnc ℓ Pt) HB (c4.data.regs regHp) c4.data.mem (PrefixExecSigmaTy S ℓ Pt) s
      (c4.data.regs regSt)
    rw [hStEq]
    have hHp_ge0 : c0.data.regs regHp ≤ c4.data.regs regHp := by
      rw [hHpEq, hc3_step, hc3_exec.2.2.1, hc2a_hp]; exact hc1_exec.2.1 ▸ hc2_disc.2.1
    refine Repr_mono w (aEnc ℓ Pt) _ hHp_ge0 _ _ _ ?_
    refine Repr_transfer w (aEnc ℓ Pt) (fun a ha1 ha2 => ?_) le_rfl (PrefixExecSigmaTy S ℓ Pt) s _ hRepr_c0
    have h1 := hc4_serPost.2.2.2.2.2.1 a (lt_of_lt_of_le ha2 (by omega))
    rw [h1, hc3_step, hc3_exec.2.2.2.2, hc2a_mem]
    exact hc2_memBelow a ha1 ha2
  have hRun4 : ∀ F4, 1 ≤ F4 →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F4 c4 = pure (some (out, cEnd)) := by
    intro F4 hF4
    obtain ⟨F4', rfl⟩ : ∃ F4', F4 = F4' + 1 := ⟨F4 - 1, by omega⟩
    rw [ramRunWithin_halt w RAMMacros.none p fuel c4 regOut regLen (by rw [hc4_pc]; exact hHaltAt)
      hOutFit hc4_halt_time F4']
    dsimp only [haltOut] at hOutEq
    rw [hOutEq]
  have hRun3 : ∀ F3, tSH' + 1 ≤ F3 →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F3 c3 = pure (some (out, cEnd)) := by
    intro F3 hF3
    have h := ramRunWithin_runIn (spec := spec) w RAMMacros.none p (oSuf + 4) (oSuf + suf.length)
      (c3.time + tSH') fuel 1 (by omega) id (fun _ => pure (some (out, cEnd))) c3 F3 (by omega)
      (by rw [hSerRun]; simp)
      (fun c' hc' F' hF' => by
        rw [hSerRun] at hc'; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
        subst hc'; simpa using hRun4 F' hF')
    rw [hSerRun, obind_pure_some] at h
    simpa using h
  have hRun2 : ∀ F2, 4 + (tSH' + 1) ≤ F2 →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F2 c2 = pure (some (out, cEnd)) := by
    intro F2 hF2
    have h := ramRunWithin_runIn (spec := spec) w RAMMacros.none p oSuf (oSuf + 4)
      (c2.time + 4) fuel (tSH' + 1) (by omega) id (fun _ => pure (some (out, cEnd))) c2 F2 (by omega)
      (by rw [hLoadStRun]; simp)
      (fun c' hc' F' hF' => by
        rw [hLoadStRun] at hc'; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
        subst hc'; simpa using hRun3 F' hF')
    rw [hLoadStRun, obind_pure_some] at h
    simpa using h
  have hRun1 : ∀ F1, timeE ρ + (4 + (tSH' + 1)) ≤ F1 →
      ramRunWithin (spec := spec) w RAMMacros.none p fuel F1 c1 = pure (some (out, cEnd)) := by
    intro F1 hF1
    have h := ramRunWithin_runIn (spec := spec) w RAMMacros.none p 6 oSuf
      (c1.time + timeE ρ) fuel (4 + (tSH' + 1)) (by omega) id (fun _ => pure (some (out, cEnd)))
      c1 F1 (by omega)
      (by rw [hBodyRun]; simp)
      (fun c' hc' F' hF' => by
        rw [hBodyRun] at hc'; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
        subst hc'; simpa using hRun2 F' hF')
    rw [hBodyRun, obind_pure_some] at h
    simpa using h
  have hRun0 : ramRunPhase (spec := spec) w RAMMacros.none p fuel snap bs =
      pure (some (out, cEnd)) := by
    unfold ramRunPhase
    rw [hLoad]
    dsimp only
    have h := ramRunWithin_runIn (spec := spec) w RAMMacros.none p 0 6
      (c0.time + 6) fuel (timeE ρ + (4 + (tSH' + 1))) (by omega) id
      (fun _ => pure (some (out, cEnd))) c0 fuel (by omega)
      (by rw [hPreRun]; simp)
      (fun c' hc' F' hF' => by
        rw [hPreRun] at hc'; simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
        subst hc'; simpa using hRun1 F' hF')
    rw [hPreRun, obind_pure_some] at h
    simpa using h
  have hEvalEq : evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs =
      pure (out, ⟨cEnd.data, cEnd.touched⟩) := by
    unfold evalRAMPhase
    rw [hRun0]
    simp
  have hHaltsAt : RAMPhaseHaltsAt spec w RAMMacros.none p fuel 0 S_R ansW
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s)
      snap bs := by
    intro o ho
    rw [hRun0] at ho
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨out, cEnd, rfl, hc4_halt_time, by change c4.queries ≤ 0; omega,
      touched_card_le_of_lt hcEnd_tch le_rfl, rfl, hcEnd_inv⟩
  have hTchWhere : ∀ {o' : List Bool} {c_end : RAMCfg numRegs},
      some (o', c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < S_R := by
    intro o' c_end hm
    have hm' := supportWhere_subset_support _ _ hm
    rw [hRun0, support_pure, Set.mem_singleton_iff] at hm'
    cases Option.some.inj hm'
    exact hcEnd_tch
  have hStepRaw := ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw0 hNE le_rfl hHaltsAt hTchWhere
  have hStep : RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramPhaseHaltsStepAt_mono
      le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) hStepRaw
  refine ⟨⟨⟨cEnd.data, cEnd.touched⟩, hEvalEq, hcEnd_inv, hcEnd_tch⟩, hStep,
    fun c' _ => ramMPrimCountAt_of_qfree spec hQF_p fuel c',
    fun c' _ => ramMPrimWordsAt_of_qfree spec hQF_p fuel c',
    fun qBufOK c' _ => ramCanonQueriesWhere_of_qfree spec qBufOK hQF_p fuel c'⟩

/-- **Stage-1 `.revealDhSecrets` handler execution spec (`revDhPreProg_spec`):**
under `120 * nIO + 10_000_000 ≤ min Δ fuel`, `Hmax + 60 * nIO + 10_000_000 ≤ S_R`, and
`290 * nDh ≤ nIO`, `revDhPreProg` halts deterministically in `0` queries returning
`false :: BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s)` with bit length
`≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets))`, stepping `InvN` from
`k + 1` to `k`. -/
theorem revDhPreProg_spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart nIO FB HB Δ Q S_R fuel : ℕ)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {nInst k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    {bs : List Bool}
    (hk : k < Q)
    (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hShort : PrefixKeyKiAndShortInv nInst s)
    (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs)
    (hLay : LayoutOK FB HB 2 60)
    (hFitsSR : Fits w S_R)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO)
    (hDelta : 120 * nIO + 10000000 ≤ Δ)
    (hHmax : Hmax HB Δ Q + 60 * nIO + 10000000 ≤ S_R)
    (hFuel : 120 * nIO + 10000000 ≤ fuel) :
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let p := revDhPreProg S ℓ w Pt FB nDh
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) := extractDhSecretsResp S ℓ Pt nDh s
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp
    let out := false :: respBits
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp ∧
    BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets)) resp ∧
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (out, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = out ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs := by
  intro nDh p resp respBits out
  have hSum := extractDhSecretsVal_sum_le S ℓ Pt nDh s
  obtain ⟨hs1, hs2, hs3, hs4⟩ := extractDhSecretsVal_short S ℓ Pt nDh hShort
  have hRespLen_nDh : respBits.length ≤ 290 * nDh + 14 :=
    (encode_dhSecretsResp_len_le _ _ _ _ hs1 hs2 hs3 hs4).trans (by omega)
  have hRespLen_bud : respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) :=
    bhAnsBudget_dhSecretsResp_le S ℓ b qStart _ _ _ _ hs1 hs2 hs3 hs4 hSum
  have hDec : (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp :=
    bhGame_decR_dhSecretsResp S ℓ _ _ _ _
  have hSerTime : (revDhPreSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) ≤
      50 * respBits.length + 370 := revDhPreSer_time_le ℓ w Pt (extractDhSecretsVal S ℓ Pt nDh s)
  have hBitsEq : (revDhPreSer ℓ w Pt).bits (extractDhSecretsVal S ℓ Pt nDh s) = out :=
    revDhPreSer_bits ℓ w Pt (extractDhSecretsVal S ℓ Pt nDh s)
  have hS_R_ge_nIO : nDh ≤ S_R := by
    have : 290 * nDh ≤ nIO := hnDhIO
    clear * - this hHmax; omega
  have hBD : 35 * (28 * nDh + 200) ≤ Δ := by
    have : 290 * nDh ≤ nIO := hnDhIO
    clear * - this hDelta; omega
  have hHM : Hmax HB Δ Q + (50 * nIO + 2000) ≤ S_R := by
    have h1 : Hmax HB Δ Q + (50 * nIO + 2000) ≤ Hmax HB Δ Q + 60 * nIO + 10000000 := by
      rw [Nat.add_assoc (Hmax HB Δ Q)]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right nIO (by decide)) (by decide)) _
    exact h1.trans hHmax
  have hTS : 3 + (5 + (revDhPreSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) + 5) ≤
      50 * nIO + 2000 := by
    have h1 : 290 * nDh ≤ nIO := hnDhIO
    generalize (revDhPreSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) = tSer at hSerTime ⊢
    generalize respBits.length = rLen at hSerTime hRespLen_nDh
    clear * - hSerTime hRespLen_nDh h1; omega
  have hFL : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤ fuel := by
    have h1 : 290 * nDh ≤ nIO := hnDhIO
    have h2 : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤
        120 * nIO + 10000000 := by
      generalize nDh = a at h1 ⊢
      clear * - h1; omega
    exact h2.trans hFuel
  have hExec := revDhPhaseProg_exec spec hWin FB HB Δ Q S_R nDh (50 * nIO + 2000) fuel
    (revDhPreSer ℓ w Pt) (revDhPreSer_t ℓ w Pt)
    (fun o => by
      dsimp only [revDhPreSer, dhSecretsArmS, nsersPrefixed]
      exact plainProg_app_loc (plainProg_wrConstSeq regLen [false] o)
        (plainProg_app_loc (plainProg_wrConstSeq regLen _ _)
          (plainProg_noTblSer regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
            ⟨trivial, trivial, trivial, trivial⟩ [] _)))
    ansW hNE hk hInv hMem hIn hLay hFitsSR (fits_mono hFitsSR hS_R_ge_nIO)
    hBD hHM hTS hFL
  rw [hBitsEq] at hExec
  exact ⟨hRespLen_bud, hDec, trivial, hExec⟩

/-- **Stage-2 `.revealDhSecrets` handler execution spec (`revDhPostProg_spec`):**
under `120 * nIO + 10_000_000 ≤ min Δ fuel`, `Hmax + 60 * nIO + 10_000_000 ≤ S_R`, and
`290 * nDh ≤ nIO`, `revDhPostProg` halts deterministically in `0` queries returning
`BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s)` with bit length
`≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets))`, stepping `InvN` from
`k + 1` to `k`. -/
theorem revDhPostProg_spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart nIO FB HB Δ Q S_R fuel : ℕ)
    (ansW : spec.Domain → ℕ) (hNE : ShortAnsNonemptyAt spec ansW)
    {nInst k : ℕ} {snap : RAMSnapshot numRegs} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    {bs : List Bool}
    (hk : k < Q)
    (hInv : InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) (k + 1) snap s)
    (hShort : PrefixKeyKiAndShortInv nInst s)
    (hMem : ∀ a ∈ snap.touched, a < S_R)
    (hIn : InOK w HB bs)
    (hLay : LayoutOK FB HB 2 60)
    (hFitsSR : Fits w S_R)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ nIO)
    (hDelta : 120 * nIO + 10000000 ≤ Δ)
    (hHmax : Hmax HB Δ Q + 60 * nIO + 10000000 ≤ S_R)
    (hFuel : 120 * nIO + 10000000 ≤ fuel) :
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let p := revDhPostProg S ℓ w Pt FB nDh
    let resp : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets)) := extractDhSecretsResp S ℓ Pt nDh s
    let respBits := @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) resp
    respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
    (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp ∧
    BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets)) resp ∧
    (∃ snap',
      evalRAMPhase (spec := spec) w RAMMacros.none p fuel snap bs = pure (respBits, snap') ∧
      InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k snap' s ∧
      (∀ a ∈ snap'.touched, a < S_R)) ∧
    RAMPhaseHaltsStepAt spec w p fuel 0 S_R ansW (fun t => ∀ a ∈ t, a < S_R)
      (fun o sn => o = respBits ∧ InvN w (aEnc ℓ Pt) HB Δ Q (PrefixExecSigmaTy S ℓ Pt) k sn s ∧
        ∀ a ∈ sn.touched, a < S_R) snap bs ∧
    RAMPhaseMPrimCountAt spec w p fuel 0 ansW snap bs ∧
    RAMPhaseMPrimWordsAt spec w p fuel 0 ansW snap bs ∧
    ∀ qBufOK, RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansW snap bs := by
  intro nDh p resp respBits
  have hSum := extractDhSecretsVal_sum_le S ℓ Pt nDh s
  obtain ⟨hs1, hs2, hs3, hs4⟩ := extractDhSecretsVal_short S ℓ Pt nDh hShort
  have hRespLen_nDh : respBits.length ≤ 290 * nDh + 14 :=
    (encode_dhSecretsResp_len_le _ _ _ _ hs1 hs2 hs3 hs4).trans (by omega)
  have hRespLen_bud : respBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) :=
    bhAnsBudget_dhSecretsResp_le S ℓ b qStart _ _ _ _ hs1 hs2 hs3 hs4 hSum
  have hDec : (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) respBits = resp :=
    bhGame_decR_dhSecretsResp S ℓ _ _ _ _
  have hSerTime : (revDhPostSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) ≤
      50 * respBits.length + 350 := revDhPostSer_time_le ℓ w Pt (extractDhSecretsVal S ℓ Pt nDh s)
  have hBitsEq : (revDhPostSer ℓ w Pt).bits (extractDhSecretsVal S ℓ Pt nDh s) = respBits :=
    revDhPostSer_bits ℓ w Pt (extractDhSecretsVal S ℓ Pt nDh s)
  have hS_R_ge_nIO : nDh ≤ S_R := by
    have : 290 * nDh ≤ nIO := hnDhIO
    clear * - this hHmax; omega
  have hBD : 35 * (28 * nDh + 200) ≤ Δ := by
    have : 290 * nDh ≤ nIO := hnDhIO
    clear * - this hDelta; omega
  have hHM : Hmax HB Δ Q + (50 * nIO + 2000) ≤ S_R := by
    have h1 : Hmax HB Δ Q + (50 * nIO + 2000) ≤ Hmax HB Δ Q + 60 * nIO + 10000000 := by
      rw [Nat.add_assoc (Hmax HB Δ Q)]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right nIO (by decide)) (by decide)) _
    exact h1.trans hHmax
  have hTS : 3 + (5 + (revDhPostSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) + 5) ≤
      50 * nIO + 2000 := by
    have h1 : 290 * nDh ≤ nIO := hnDhIO
    generalize (revDhPostSer ℓ w Pt).time (extractDhSecretsVal S ℓ Pt nDh s) = tSer at hSerTime ⊢
    generalize respBits.length = rLen at hSerTime hRespLen_nDh
    clear * - hSerTime hRespLen_nDh h1; omega
  have hFL : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤ fuel := by
    have h1 : 290 * nDh ≤ nIO := hnDhIO
    have h2 : 6 + 35 * (28 * nDh + 200) + 4 + (3 + 2 * (50 * nIO + 2000)) + 1 ≤
        120 * nIO + 10000000 := by
      generalize nDh = a at h1 ⊢
      clear * - h1; omega
    exact h2.trans hFuel
  have hExec := revDhPhaseProg_exec spec hWin FB HB Δ Q S_R nDh (50 * nIO + 2000) fuel
    (revDhPostSer ℓ w Pt) (revDhPostSer_t ℓ w Pt)
    (fun o => by
      dsimp only [revDhPostSer, dhSecretsArmS, nsersPrefixed]
      exact plainProg_app_loc (plainProg_wrConstSeq regLen _ o)
        (plainProg_noTblSer regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
          ⟨trivial, trivial, trivial, trivial⟩ [] _))
    ansW hNE hk hInv hMem hIn hLay hFitsSR (fits_mono hFitsSR hS_R_ge_nIO)
    hBD hHM hTS hFL
  rw [hBitsEq] at hExec
  exact ⟨hRespLen_bud, hDec, trivial, hExec⟩

end Execution

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh

