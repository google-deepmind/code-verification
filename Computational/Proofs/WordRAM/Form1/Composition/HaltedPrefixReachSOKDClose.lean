/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`adapterBaseMP` in Regime A/B `X25519Pt` witnesses)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (`haltedPurePrefixRed2Sat`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`haltedPurePrefixRed2Guarded`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (`SatPrefixWalkShp`, `GuardedPrefixWalkShp`, `GuardedPrefixReachOK`, `GuardedPrefixReachOKEx`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
-- proof-setup: allow-public-import (`PrefixCanonicalInv`, `PrefixCanonicalPreInv`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
-- proof-setup: allow-public-import (`PrefixLiftActiveTag` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
-- proof-setup: allow-public-import (`GsTight` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr
-- proof-setup: allow-public-import (`PausedT`, `PrefixReach1`, `PrefixReachP`, `PrefixReach2`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
-- proof-setup: allow-public-import (`prefixHonestAnsPred`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
-- proof-setup: allow-public-import (`prefixLiftQueryCodecSpecInst`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`X25519Pt` in Regime A/B witnesses)
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB2
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.NormNum

/-!
# `#67` Track A `SOKPre` Closure: `SatPrefixWalkShp`, `GuardedPrefixWalkShp`, & 6-Phase `compFitsW` (`HaltedPrefixReachSOKDClose`)

Untrusted, proofs only (`Computational/Proofs/`). Closes `#67` (`COMP-SESS-1`) Track A by
combining:
* Non-DR `SOKPre` subprograms (`HaltedPrefixReachSOKD{SubA,SubA2,SubB,SubC}`: `emptyDrvState`,
  `drvSetBit`, `defaultPrefixCtx`, `promoteSlotK`, `finishPrefix`, `extSmStep`, `kiStep`,
  `localStart`),
* Local DR session step `compFitsW` & walker shape (`HaltedPrefixReachSOKDDr`:
  `haltedStepLocalSmGenC_prefix_{compFitsW,prefixReachShp}{,_tight,_canonical}`), and
* Track B's closed 4-phase state semantics (`HaltedPrefixPhaseSem`: `PrefixCanonicalInv`,
  `PrefixCanonicalPreInv`, `guardedPrefixReachOK_and_ex_closed`).

Exports:
1. **Canonical API (`PrefixCanonicalInv` / `PrefixCanonicalPreInv`, under `8 * qTot + 13 ≤ 2 ^ 144`)**:
   `satPrefixWalkShp_canonical`, `guardedPrefixWalkShp_canonical`,
   `guardedPrefixReachOK_and_ex_canonical`,
   `haltedPurePrefixRed2Sat_phases_compFitsW_canonical`, and
   `haltedPurePrefixRed2Guarded_phases_compFitsW_canonical` (polymorphic in `A`, plus
   `_lift`, `_nIO`, `_honest`, and `_qcs` specializations).
2. **Unconditional Tight API (ZERO `8 * qTot + 13 ≤ 2 ^ 144` ceiling across all `64 ≤ w ≤ 192`)**:
   `PrefixReach1Tight`, `PrefixReachPTight`, `PrefixReachPTightEx`, `PrefixReach2Tight`,
   `prefixReachTight_reach_ok` (both `t`-indexed and `∃ t`-packaged 5-conjunct `reach_ok` on
   `Rp' := haltedPurePrefixRed2Guarded`),
   `haltedPurePrefixRed2Sat_phases_compFitsW_tight`, and
   `haltedPurePrefixRed2Guarded_phases_compFitsW_tight` (plus `_lift`, `_nIO`, `_honest`, `_qcs`).
3. **Closed Zero-Binder `X25519Pt` Regime A & Regime B Witnesses**:
   `haltedPrefixReachSOKD_witness_regimeA_w64`, `_regimeA_lmax`, `_regimeB_w192_n130`,
   `_regimeB_lmax` (no `ramWireMax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose

section BridgePart

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eSig)
open _root_.ReductionDsl (AtomicSort Ty atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SatG
  ghostSnapWFW_mono_ep ghostSnapWFW_sat_2pow20 satG_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (drvStepShp gsStepShp
  initEntryStepShp instElStepShp mirSendElShp mirStepShp prefixStepShp respEntryStepShp
  satG_fin_of_le32 sessHStepShp stStepShp wireTightBaseShp wireTightBaseShp_mono wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixKeyLenInv
  PrefixStateSem prefixDrvWalkShp prefixReachShp prefixSessHWalkShp prefixUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy uniformShp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. Two-Way `wireTightShp` ↔ `prefixUniformShp` Combinators -/

@[expose] def TightAdmSort : AtomicSort → Prop
  | .fin m => m ≤ 2 ^ 32
  | .ghostSt | .pt | .binSt => False
  | .pbytes _ | .bytes _ | .pu32 | .u32 | .u8 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain => True

@[expose] def TightAdm {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Prop
  | .base bs => TightAdmSort bs
  | .unit | .bool | .nat => True
  | .opt t | .tbl t | .list t => TightAdm t
  | .prod t u | .sum t u => TightAdm t ∧ TightAdm u

@[expose] def noFinOrGhostSort : AtomicSort → Bool
  | .fin _ | .ghostSt | .pt | .binSt => false
  | .pbytes _ | .bytes _ | .pu32 | .u32 | .u8 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain => true

@[expose] def noFinOrGhostTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base bs => noFinOrGhostSort bs
  | .unit | .bool | .nat => true
  | .opt t | .tbl t | .list t => noFinOrGhostTy t
  | .prod t u | .sum t u => noFinOrGhostTy t && noFinOrGhostTy u

private theorem tightAdm_of_bool_go {ℓ : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)), noFinOrGhostTy t = true → TightAdm t
  | .base bs, h => by
      cases bs with
      | fin _ | ghostSt | pt | binSt => exact Bool.noConfusion h
      | pbytes _ | bytes _ | pu32 | u32 | u8 | u64 | bv128 | bv256 | bv512
      | pk | idKey | plain => trivial
  | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .tbl t, h | .list t, h => tightAdm_of_bool_go t h
  | .prod t u, h | .sum t u, h =>
      ⟨tightAdm_of_bool_go t (Bool.and_eq_true_iff.1 h).1,
       tightAdm_of_bool_go u (Bool.and_eq_true_iff.1 h).2⟩

theorem tightAdm_of_bool {ℓ : ℕ} {Pt : Type} {t : Ty (atomicSig ℓ Pt)}
    (h : noFinOrGhostTy t = true) : TightAdm t :=
  tightAdm_of_bool_go t h

theorem tightAdm_sidT {ℓ : ℕ} {Pt : Type} {S : Setup} (hS : SetupFits32 S) :
    TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  exact ⟨⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩

theorem satG_wireTightBase_of_sat {ℓ wC bC : ℕ} {Pt : Type} [BitCodec Pt]
    {bs : AtomicSort} {v : (atomicSig ℓ Pt).den bs}
    (hs : Sat (aEnc ℓ Pt) (.base bs) (wC, bC) v)
    (hadm : TightAdmSort bs) :
    SatG ℓ Pt (.base bs) (wireTightBaseShp ℓ bC bs) v := by
  cases bs with
  | pbytes k =>
      have hlen : (aEnc ℓ Pt (.pbytes k) v).length ≤ bC := hs.2
      have h9 := aEnc_pbytes_length ℓ Pt k v
      have hv : v.length ≤ bC / 9 := by omega
      refine ⟨?_, hlen⟩
      show (v.length + k.val - 1) / k.val ≤ (bC / 9) / k.val + 1
      calc (v.length + k.val - 1) / k.val
          ≤ (bC / 9 + k.val) / k.val := Nat.div_le_div_right (by have := k.pos; omega)
        _ = (bC / 9) / k.val + 1 := Nat.add_div_right _ k.pos
  | bytes k =>
      have hlen : (aEnc ℓ Pt (.bytes k) v).length ≤ bC := hs.2
      have h9 := aEnc_bytes_length ℓ Pt k v
      have hv : v.length ≤ bC / 9 := by omega
      refine ⟨?_, hlen⟩
      show (v.length + k.val - 1) / k.val ≤ (bC / 9) / k.val + 1
      calc (v.length + k.val - 1) / k.val
          ≤ (bC / 9 + k.val) / k.val := Nat.div_le_div_right (by have := k.pos; omega)
        _ = (bC / 9) / k.val + 1 := Nat.add_div_right _ k.pos
  | fin m => exact satG_fin_of_le32 hadm v
  | pu32 | u32 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 32 from encode_bv_length _]⟩
  | u8 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 8 from encode_bv_length _]⟩
  | u64 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 64 from encode_bv_length _]⟩
  | bv128 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 128 from encode_bv_length _]⟩
  | bv256 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 256 from encode_bv_length _]⟩
  | bv512 =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 512 from encode_bv_length _]⟩
  | pk =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by show (BitCodec.encode v.bytes).length ≤ 256; rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]⟩
  | idKey =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by show (BitCodec.encode v.publicKey.bytes).length ≤ 256; rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]⟩
  | plain =>
      dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      refine ⟨by omega, ?_⟩
      show (BitCodec.encode v).length ≤ 8 * ℓ
      rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]
  | ghostSt | pt | binSt => exact False.elim hadm

private theorem satG_wireTightShp_of_uniform_go {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (v : t.denote),
      Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v →
      TightAdm t →
      SatG ℓ Pt t (wireTightShp ℓ nC lC bC t) v
  | .base _, _, hs, hadm => satG_wireTightBase_of_sat hs hadm
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, hs, _ => hs
  | .opt _, none, _, _ => trivial
  | .opt t, some x, hs, hadm => satG_wireTightShp_of_uniform_go t x hs hadm
  | .prod t u, (x, y), hs, hadm =>
      ⟨satG_wireTightShp_of_uniform_go t x hs.1 hadm.1,
       satG_wireTightShp_of_uniform_go u y hs.2 hadm.2⟩
  | .sum t _, .inl x, hs, hadm =>
      satG_wireTightShp_of_uniform_go t x hs hadm.1
  | .sum _ u, .inr y, hs, hadm =>
      satG_wireTightShp_of_uniform_go u y hs hadm.2
  | .list t, _, hs, hadm =>
      ⟨hs.1, fun x hx => satG_wireTightShp_of_uniform_go t x (hs.2 x hx) hadm⟩
  | .tbl t, f, hs, hadm =>
      fun i => satG_wireTightShp_of_uniform_go t (f i) (hs i) hadm

@[expose] def noListTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base _ | .unit | .bool | .nat => true
  | .list _ => false
  | .opt t | .tbl t => noListTy t
  | .prod t u | .sum t u => noListTy t && noListTy u

private theorem satG_wireTightShp0_of_uniform_go {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (v : t.denote),
      Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v →
      TightAdm t →
      noListTy t = true →
      SatG ℓ Pt t (wireTightShp ℓ nC 0 bC t) v
  | .base _, _, hs, hadm, _ => satG_wireTightBase_of_sat hs hadm
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, hs, _, _ => hs
  | .opt _, none, _, _, _ => trivial
  | .opt t, some x, hs, hadm, hnl => satG_wireTightShp0_of_uniform_go t x hs hadm hnl
  | .prod t u, (x, y), hs, hadm, hnl =>
      ⟨satG_wireTightShp0_of_uniform_go t x hs.1 hadm.1 (Bool.and_eq_true_iff.1 hnl).1,
       satG_wireTightShp0_of_uniform_go u y hs.2 hadm.2 (Bool.and_eq_true_iff.1 hnl).2⟩
  | .sum t _, .inl x, hs, hadm, hnl =>
      satG_wireTightShp0_of_uniform_go t x hs hadm.1 (Bool.and_eq_true_iff.1 hnl).1
  | .sum _ u, .inr y, hs, hadm, hnl =>
      satG_wireTightShp0_of_uniform_go u y hs hadm.2 (Bool.and_eq_true_iff.1 hnl).2
  | .list _, _, _, _, hnl => Bool.noConfusion hnl
  | .tbl t, f, hs, hadm, hnl =>
      fun i => satG_wireTightShp0_of_uniform_go t (f i) (hs i) hadm hnl

theorem satG_wireTightShp0_of_uniform {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (wC bC lC nC : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hs : Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v)
    (hadm : TightAdm t) (hnl : noListTy t = true) :
    SatG ℓ Pt t (wireTightShp ℓ nC 0 bC t) v :=
  satG_wireTightShp0_of_uniform_go t v hs hadm hnl

theorem satG_wireTightShp_of_uniform {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (wC bC lC nC : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hs : Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v)
    (hadm : TightAdm t) :
    SatG ℓ Pt t (wireTightShp ℓ nC lC bC t) v :=
  satG_wireTightShp_of_uniform_go t v hs hadm

@[expose] def noPlainMin32Sort : AtomicSort → Bool
  | .pbytes k | .bytes k => Nat.ble 32 k.val
  | .pu32 | .u32 | .u8 | .u64 | .bv128 | .bv256 | .bv512 | .pk | .idKey | .pt | .fin _ => true
  | .plain | .ghostSt | .binSt => false

@[expose] def noPlainMin32Ty {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base bs => noPlainMin32Sort bs
  | .unit | .bool | .nat => true
  | .opt t | .tbl t | .list t => noPlainMin32Ty t
  | .prod t u | .sum t u => noPlainMin32Ty t && noPlainMin32Ty u

private theorem sat_uniform_of_wireTightShp_go {ℓ wC bC l₀ lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    (hwBlk : (bC / 9) / 32 + 1 ≤ wC) (hw32 : 32 ≤ wC) (hb512 : 512 ≤ bC) (hl : l₀ ≤ lC) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (v : t.denote),
      SatG ℓ Pt t (wireTightShp ℓ nC l₀ bC t) v →
      noPlainMin32Ty t = true →
      Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v
  | .base bs, _, hs, hm => by
      cases bs with
      | pbytes k =>
          have hk : 32 ≤ k.val := Nat.ble_eq ▸ hm
          have hdiv : (bC / 9) / k.val ≤ (bC / 9) / 32 := Nat.div_le_div_left hk (by decide)
          dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp] at hs
          dsimp only [Sat, prefixUniformShp, uniformShp]
          exact ⟨hs.1.trans ((Nat.add_le_add_right hdiv 1).trans hwBlk), hs.2⟩
      | bytes k =>
          have hk : 32 ≤ k.val := Nat.ble_eq ▸ hm
          have hdiv : (bC / 9) / k.val ≤ (bC / 9) / 32 := Nat.div_le_div_left hk (by decide)
          dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp] at hs
          dsimp only [Sat, prefixUniformShp, uniformShp]
          exact ⟨hs.1.trans ((Nat.add_le_add_right hdiv 1).trans hwBlk), hs.2⟩
      | pu32 | u32 | u8 | u64 | bv128 | bv256 | bv512 | pk | idKey | pt | fin _ =>
          dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp] at hs
          dsimp only [Sat, prefixUniformShp, uniformShp]
          exact ⟨hs.1.trans (by omega), hs.2.trans (by omega)⟩
      | plain | ghostSt | binSt => exact Bool.noConfusion hm
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, hs, _ => hs
  | .opt _, none, _, _ => trivial
  | .opt t, some x, hs, hm => sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t x hs hm
  | .prod t u, (x, y), hs, hm =>
      ⟨sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t x hs.1 (Bool.and_eq_true_iff.1 hm).1,
       sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl u y hs.2 (Bool.and_eq_true_iff.1 hm).2⟩
  | .sum t _, .inl x, hs, hm =>
      sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t x hs (Bool.and_eq_true_iff.1 hm).1
  | .sum _ u, .inr y, hs, hm =>
      sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl u y hs (Bool.and_eq_true_iff.1 hm).2
  | .list t, _, hs, hm =>
      ⟨hs.1.trans hl, fun x hx => sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t x (hs.2 x hx) hm⟩
  | .tbl t, f, hs, hm =>
      fun i => sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t (f i) (hs i) hm

theorem sat_uniform_of_wireTightShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (wC bC l₀ lC nC : ℕ)
    (hwBlk : (bC / 9) / 32 + 1 ≤ wC) (hw32 : 32 ≤ wC) (hb512 : 512 ≤ bC) (hl : l₀ ≤ lC)
    (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hs : SatG ℓ Pt t (wireTightShp ℓ nC l₀ bC t) v)
    (hm : noPlainMin32Ty t = true) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v :=
  sat_uniform_of_wireTightShp_go hwBlk hw32 hb512 hl t v hs hm

/-! ## §2. Forward Bridge (`PrefixReach → SatG prefixStepShp`) -/

private theorem sat_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {st : Shp t} {su : Shp u} {v : (Ty.prod t u).denote}
    (h : Sat (aEnc ℓ Pt) (.prod t u) (st, su) v) :
    Sat (aEnc ℓ Pt) t st v.1 ∧ Sat (aEnc ℓ Pt) u su v.2 := h

private theorem sat_prod_mk {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {st : Shp t} {su : Shp u} {v : (Ty.prod t u).denote}
    (h1 : Sat (aEnc ℓ Pt) t st v.1) (h2 : Sat (aEnc ℓ Pt) u su v.2) :
    Sat (aEnc ℓ Pt) (.prod t u) (st, su) v := ⟨h1, h2⟩

private theorem sat_uniform_prod {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {v : (Ty.prod t u).denote}
    (h : Sat (aEnc ℓ Pt) (.prod t u) (prefixUniformShp wC bC lC nC (.prod t u)) v) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v.1 ∧
      Sat (aEnc ℓ Pt) u (prefixUniformShp wC bC lC nC u) v.2 := h

private theorem sat_uniform_prod_mk {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {v : (Ty.prod t u).denote}
    (h1 : Sat (aEnc ℓ Pt) t (prefixUniformShp wC bC lC nC t) v.1)
    (h2 : Sat (aEnc ℓ Pt) u (prefixUniformShp wC bC lC nC u) v.2) :
    Sat (aEnc ℓ Pt) (.prod t u) (prefixUniformShp wC bC lC nC (.prod t u)) v := ⟨h1, h2⟩

private theorem sat_liftUniform_prod {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {a b : Ty (e2eSig ℓ)} {v : (liftTy (Pt := Pt) (.prod a b)).denote}
    (h : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (.prod a b))
      (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) (.prod a b))) v) :
    Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) a) (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) a)) v.1 ∧
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) b) (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) b)) v.2 := h

private theorem sat_liftUniform_prod_mk {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {a b : Ty (e2eSig ℓ)} {v : (liftTy (Pt := Pt) (.prod a b)).denote}
    (h1 : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) a) (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) a)) v.1)
    (h2 : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) b) (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) b)) v.2) :
    Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (.prod a b))
      (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) (.prod a b))) v := ⟨h1, h2⟩

private theorem sat_liftUniform_list {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {a : Ty (e2eSig ℓ)} {xs : List (liftTy (Pt := Pt) a).denote}
    (h : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (.list a))
      (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) (.list a))) xs) :
    xs.length ≤ lC ∧
      ∀ x ∈ xs, Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) a)
        (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) a)) x := h

private theorem sat_liftUniform_list_mk {ℓ wC bC lC nC : ℕ} {Pt : Type} [BitCodec Pt]
    {a : Ty (e2eSig ℓ)} {xs : List (liftTy (Pt := Pt) a).denote}
    (hl : xs.length ≤ lC)
    (he : ∀ x ∈ xs, Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) a)
      (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) a)) x) :
    Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (.list a))
      (prefixUniformShp wC bC lC nC (liftTy (Pt := Pt) (.list a))) xs := ⟨hl, he⟩

private theorem satG_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {st : Shp t} {su : Shp u} {v : (Ty.prod t u).denote}
    (h : SatG ℓ Pt (.prod t u) (st, su) v) :
    SatG ℓ Pt t st v.1 ∧ SatG ℓ Pt u su v.2 := h

private theorem satG_prod_mk {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} {st : Shp t} {su : Shp u} {v : (Ty.prod t u).denote}
    (h1 : SatG ℓ Pt t st v.1) (h2 : SatG ℓ Pt u su v.2) :
    SatG ℓ Pt (.prod t u) (st, su) v := ⟨h1, h2⟩

private theorem satG_lift_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {a b : Ty (e2eSig ℓ)} {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {v : (liftTy (Pt := Pt) (.prod a b)).denote}
    (h : SatG ℓ Pt (liftTy (Pt := Pt) (.prod a b)) (sa, sb) v) :
    SatG ℓ Pt (liftTy (Pt := Pt) a) sa v.1 ∧ SatG ℓ Pt (liftTy (Pt := Pt) b) sb v.2 := h

private theorem satG_lift_prod_mk {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {a b : Ty (e2eSig ℓ)} {sa : Shp (liftTy (Pt := Pt) a)} {sb : Shp (liftTy (Pt := Pt) b)}
    {v : (liftTy (Pt := Pt) (.prod a b)).denote}
    (h1 : SatG ℓ Pt (liftTy (Pt := Pt) a) sa v.1)
    (h2 : SatG ℓ Pt (liftTy (Pt := Pt) b) sb v.2) :
    SatG ℓ Pt (liftTy (Pt := Pt) (.prod a b)) (sa, sb) v := ⟨h1, h2⟩

private theorem satG_list {ℓ lC : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {xs : List t.denote}
    (h : SatG ℓ Pt (.list t) (lC, s) xs) :
    xs.length ≤ lC ∧ ∀ x ∈ xs, SatG ℓ Pt t s x := h

private theorem satG_list_mk {ℓ lC : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {xs : List t.denote}
    (hl : xs.length ≤ lC) (he : ∀ x ∈ xs, SatG ℓ Pt t s x) :
    SatG ℓ Pt (.list t) (lC, s) xs := ⟨hl, he⟩

private theorem satG_lift_bool {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {b : Bool} :
    SatG ℓ Pt (liftTy .bool) () b := trivial

private theorem sat_list_mk {ℓ lC : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {xs : List t.denote}
    (hl : xs.length ≤ lC) (he : ∀ x ∈ xs, Sat (aEnc ℓ Pt) t s x) :
    Sat (aEnc ℓ Pt) (.list t) (lC, s) xs := ⟨hl, he⟩

theorem satG_mirStepShp_of_walk {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO u : ℕ} (hS : SetupFits32 S)
    {mir : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ)).denote}
    (hMir :
      let small := fun (t : Ty (atomicSig ℓ Pt)) => prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t
      let sendEntryShp :=
        (small (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
         (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (2 * u) (2 ^ 32)
            (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT),
          small (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))
      Sat (aEnc ℓ Pt)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ))
        ((2 * u, small _), ((2 * u, small _), ((2 * u, small _), (2 * u, sendEntryShp)))) mir) :
    SatG ℓ Pt _ (mirStepShp S ℓ nIO u Pt) mir := by
  have haSid := tightAdm_sidT (ℓ := ℓ) (Pt := Pt) hS
  have haBnd : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT) :=
    tightAdm_of_bool rfl
  have haHdr : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) :=
    tightAdm_of_bool rfl
  dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy] at hMir
  dsimp only [mirStepShp, mirSendElShp, Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy]
  have p0 := sat_prod hMir; have hm0 := p0.1; have mr1 := p0.2
  have p1 := sat_prod mr1; have hm1 := p1.1; have mr2 := p1.2
  have p2 := sat_prod mr2; have hm2 := p2.1; have hm3 := p2.2
  have f0 := satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt)
      (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)))
    ⟨hm0.1, hm0.2⟩ ⟨hS.1, trivial⟩
  have f1 := satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt)
      (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBundleEntryTy S)))
    ⟨hm1.1, hm1.2⟩ ⟨⟨hS.1, hS.2.1⟩, trivial, trivial⟩
  have f2 := satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt)
      (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorOpkEntryTy S)))
    ⟨hm2.1, hm2.2⟩ ⟨⟨hS.1, hS.2.1, hS.2.2.1⟩, trivial⟩
  have f3 := satG_list_mk hm3.1 fun x hx => by
    have sx := sat_prod (hm3.2 x hx)
    have sx2 := sat_prod sx.2
    exact satG_lift_prod_mk
      (satG_wireTightShp0_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
        (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) sx.1 haSid rfl)
      (satG_lift_prod_mk
        (satG_wireTightShp0_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (2 * u) (2 ^ 32)
          (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT) sx2.1 haBnd rfl)
        (satG_wireTightShp0_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
          (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) sx2.2 haHdr rfl))
  exact satG_lift_prod_mk f0 (satG_lift_prod_mk f1 (satG_lift_prod_mk f2 f3))

theorem satG_gsStepShp_of_walk {Pt : Type} [BitCodec Pt]
    {ℓ u : ℕ} (hu191 : u ≤ 2 ^ 191)
    {gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote}
    (hsg : Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))) gs)
    (hwfA : GhostSnapWFW u gs.1.1) (hwfB : GhostSnapWFW u gs.1.2) :
    SatG ℓ Pt (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))
      (gsStepShp ℓ u Pt) gs := by
  have hgSat : ∀ g : GhostState Bytes, GhostSnapWFW u g →
      SatG ℓ Pt (.base .ghostSt) (2 ^ 20 + (4 * u + 4), 2 ^ 25) g := by
    intro g hwf
    have hs20 := ghostSnapWFW_sat_2pow20 (ℓ := ℓ) (Pt := Pt) hu191 hwf
    refine ⟨hs20.2, fun _ => ⟨⟨hs20.1.trans (Nat.le_add_right (2 ^ 20) (4 * u + 4)), hs20.2⟩, ?_⟩⟩
    change GhostSnapWFW ((2 ^ 20 + (4 * u + 4)) - 2 ^ 20) g
    rw [Nat.add_sub_cancel_left]
    exact ghostSnapWFW_mono_ep
      ((Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 3)).trans (Nat.le_add_right _ _)) hwf
  dsimp only [Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy] at hsg
  dsimp only [gsStepShp, Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy]
  have p0 := sat_liftUniform_prod hsg; have r1 := p0.2
  have p1 := sat_liftUniform_prod r1; have r2 := p1.2
  have p2 := sat_liftUniform_prod r2; have r3 := p2.2
  have p3 := sat_liftUniform_prod r3; have hep := p3.1; have r4 := p3.2
  have p4 := sat_liftUniform_prod r4; have hidx := p4.1; have r5 := p4.2
  have p5 := sat_liftUniform_prod r5; have htL := p5.1; have r6 := p5.2
  have p6 := sat_liftUniform_prod r6; have htr := sat_liftUniform_list p6.1; have r7 := p6.2
  have p7 := sat_liftUniform_prod r7; have hch := sat_liftUniform_list p7.1; have r8 := p7.2
  have p8 := sat_liftUniform_prod r8; have hcp := sat_liftUniform_list p8.1; have r9 := p8.2
  have p9 := sat_liftUniform_prod r9; have hmx := sat_liftUniform_prod p9.1; have r10 := p9.2
  have p10 := sat_liftUniform_prod r10
  have hca := sat_liftUniform_list p10.1
  have hct := sat_liftUniform_list p10.2
  have htL' : SatG ℓ Pt (.opt .nat) (4 * u + 4 + 2 ^ 32) gs.2.2.2.2.2.1 := by
    cases h : gs.2.2.2.2.2.1 with
    | none => trivial
    | some _ => rw [h] at htL; exact htL
  have f6 := satG_list_mk htr.1 fun r hr => by
    have sr0 := sat_liftUniform_prod (htr.2 r hr)
    have sr1 := sat_liftUniform_prod sr0.2
    have sr2 := sat_liftUniform_prod sr1.2
    exact satG_lift_prod_mk sr0.1
      (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .plain) sr1.1 trivial)
        (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .bytes 32) sr2.1 trivial) satG_lift_bool))
  exact satG_lift_prod_mk (satG_lift_prod_mk (hgSat gs.1.1 hwfA) (hgSat gs.1.2 hwfB))
    (satG_lift_prod_mk trivial
      (satG_lift_prod_mk trivial
        (satG_lift_prod_mk hep
          (satG_lift_prod_mk hidx
            (satG_lift_prod_mk htL'
              (satG_lift_prod_mk f6
                (satG_lift_prod_mk (satG_list_mk hch.1 hch.2)
                  (satG_lift_prod_mk (satG_list_mk hcp.1 hcp.2)
                    (satG_lift_prod_mk (satG_lift_prod_mk (fun i => hmx.1 i) (fun i => hmx.2 i))
                      (satG_lift_prod_mk (satG_list_mk hca.1 hca.2)
                        (satG_list_mk hct.1 hct.2)))))))))))

theorem satG_stStepShp_of_walk {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO u : ℕ} (hS : SetupFits32 S)
    {st : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)).denote}
    (hst : Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))
      (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))) st)
    (hKeyLen : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    SatG ℓ Pt (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))
      (stStepShp S ℓ nIO u Pt) st := by
  have haSid := tightAdm_sidT (ℓ := ℓ) (Pt := Pt) hS
  have haSp : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt)
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy) := tightAdm_of_bool rfl
  have haOp : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt)
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy) := tightAdm_of_bool rfl
  have haSe : TightAdm (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S)) :=
    ⟨haSid, tightAdm_of_bool rfl⟩
  have haRe : TightAdm (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S)) :=
    ⟨haSid, tightAdm_of_bool rfl⟩
  have haSn : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod .nat (.prod
      CryptoVerification.E2E.Costed.PU32 (.prod CryptoVerification.E2E.Costed.PU32
        (CryptoVerification.E2E.Costed.PB 32)))))) := tightAdm_of_bool rfl
  have haRo : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod
      (CryptoVerification.E2E.Costed.PB 192) CryptoVerification.E2E.Costed.drKeyT))) :=
    tightAdm_of_bool rfl
  have hKey1 := hKeyLen.1
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy] at hst
  dsimp only [stStepShp, initEntryStepShp, respEntryStepShp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy]
  have p0 := sat_liftUniform_prod hst; have r1 := p0.2
  have p1 := sat_liftUniform_prod r1; have hs1 := sat_liftUniform_list p1.1; have r2 := p1.2
  have p2 := sat_liftUniform_prod r2; have hs2 := sat_liftUniform_list p2.1; have r3 := p2.2
  have p3 := sat_liftUniform_prod r3; have hs3 := sat_liftUniform_list p3.1; have r4 := p3.2
  have p4 := sat_liftUniform_prod r4; have hs4 := sat_liftUniform_list p4.1; have r5 := p4.2
  have p5 := sat_liftUniform_prod r5; have hs5 := sat_liftUniform_list p5.1; have r6 := p5.2
  have p6 := sat_liftUniform_prod r6; have hs6 := sat_liftUniform_list p6.1; have r7 := p6.2
  have p7 := sat_liftUniform_prod r7; have hs7 := sat_liftUniform_list p7.1; have r8 := p7.2
  have p8 := sat_liftUniform_prod r8; have hs8 := p8.1; have r9 := p8.2
  have p9 := sat_liftUniform_prod r9; have hs9 := p9.1; have hs10 := sat_liftUniform_list p9.2
  have f1 := satG_list_mk hs1.1 fun e he => by
    have se0 := sat_liftUniform_prod (hs1.2 e he)
    have se1 := sat_liftUniform_prod se0.2
    have se2 := sat_liftUniform_prod se1.2
    have se3 := sat_liftUniform_prod se2.2
    have se4 := sat_liftUniform_prod se3.2
    have hikLen : e.2.2.1.length ≤ 32 := hKey1 e he
    have hikSat17 : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) e.2.2.1 := by
      refine ⟨?_, ?_⟩
      · show (e.2.2.1.length + 31) / 32 ≤ 500
        calc (e.2.2.1.length + 31) / 32 ≤ (32 + 31) / 32 :=
              Nat.div_le_div_right (Nat.add_le_add_right hikLen 31)
          _ ≤ 500 := by norm_num
      · show (aEnc ℓ Pt (.pbytes 32) e.2.2.1).length ≤ 2 ^ 17
        rw [aEnc_pbytes_length]
        calc 9 * e.2.2.1.length + 1 ≤ 9 * 32 + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 9 hikLen) 1
          _ ≤ 2 ^ 17 := by norm_num
    exact satG_lift_prod_mk se0.1
      (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .pbytes 32) se1.1 trivial)
        (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .pbytes 32) hikSat17 trivial)
          (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .pbytes 32) se3.1 trivial)
            (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .pbytes 32) se4.1 trivial)
              satG_lift_bool))))
  have f2 := satG_list_mk hs2.1 fun e he => by
    have se := sat_liftUniform_prod (hs2.2 e he)
    exact satG_lift_prod_mk se.1
      (satG_wireTightShp0_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
        (liftTy (ℓ := ℓ) (Pt := Pt)
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy)
        se.2 haSp rfl)
  have f3 := satG_list_mk hs3.1 fun e he => by
    have se := sat_liftUniform_prod (hs3.2 e he)
    exact satG_lift_prod_mk se.1
      (satG_wireTightShp0_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
        (liftTy (ℓ := ℓ) (Pt := Pt)
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy)
        se.2 haOp rfl)
  have f4 := satG_list_mk hs4.1 fun e he =>
    satG_wireTightShp0_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S))
      (hs4.2 e he) haSe rfl
  have f5 := satG_list_mk hs5.1 fun e he =>
    satG_wireTightShp0_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))
      (hs5.2 e he) haRe rfl
  have f6 := satG_list_mk hs6.1 hs6.2
  have f7 := satG_list_mk hs7.1 hs7.2
  have f8 := satG_wireTightShp_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod .nat (.prod
      CryptoVerification.E2E.Costed.PU32 (.prod CryptoVerification.E2E.Costed.PU32
        (CryptoVerification.E2E.Costed.PB 32))))))
    hs8 haSn
  have f9 := satG_wireTightShp_of_uniform (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod
      (CryptoVerification.E2E.Costed.PB 192) CryptoVerification.E2E.Costed.drKeyT)))
    hs9 haRo
  have f10 := satG_list_mk hs10.1 fun e he => by
    have se := sat_liftUniform_prod (hs10.2 e he)
    exact satG_lift_prod_mk
      (satG_wireTightBase_of_sat (bs := .pbytes 32) se.1 trivial)
      (satG_wireTightBase_of_sat (bs := .pbytes 32) se.2 trivial)
  exact satG_lift_prod_mk trivial
    (satG_lift_prod_mk f1
      (satG_lift_prod_mk f2
        (satG_lift_prod_mk f3
          (satG_lift_prod_mk f4
            (satG_lift_prod_mk f5
              (satG_lift_prod_mk f6
                (satG_lift_prod_mk f7
                  (satG_lift_prod_mk f8
                    (satG_lift_prod_mk f9 f10)))))))))

theorem satG_sessHStepShp_of_walk {Pt : Type} [BitCodec Pt]
    {ℓ u : ℕ}
    {sh : (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote}
    (hss : Sat (aEnc ℓ Pt)
      (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)
      (prefixSessHWalkShp ℓ u) sh)
    (hv1L : sh.1.2.2.1.1.length ≤ 2 ^ 17) (hv1R : sh.1.2.2.1.2.length ≤ 2 ^ 17) :
    SatG ℓ Pt (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)
      (sessHStepShp ℓ u Pt) sh := by
  have hv1Sat : ∀ v : Bytes, v.length ≤ 2 ^ 17 →
      SatG ℓ Pt (.base (.bytes 32)) (7737, 2 ^ 21) v := by
    intro v hv
    refine ⟨?_, ?_⟩
    · show (v.length + 31) / 32 ≤ 7737
      calc (v.length + 31) / 32 ≤ (2 ^ 17 + 31) / 32 :=
            Nat.div_le_div_right (Nat.add_le_add_right hv 31)
        _ ≤ 7737 := by norm_num
    · show (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 21
      rw [aEnc_bytes_length]
      calc 9 * v.length + 1 ≤ 9 * 2 ^ 17 + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 9 hv) 1
        _ ≤ 2 ^ 21 := by norm_num
  dsimp only [prefixSessHWalkShp, Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemSessionTrackT,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemTrackT] at hss
  dsimp only [sessHStepShp, Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemSessionTrackT,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemTrackT]
  have pTop := sat_prod hss; have trS := pTop.1; have hwS := pTop.2
  have t0 := sat_uniform_prod trS; have heS := t0.1; have t1 := sat_uniform_prod t0.2
  have hkcS := t1.1; have t2 := sat_uniform_prod t1.2
  have t3 := sat_uniform_prod t2.2; have hsbS := t3.1; have t4 := sat_uniform_prod t3.2
  have hscS := sat_uniform_prod t4.1; have hcdS := t4.2
  have fKc : SatG ℓ Pt (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemCoinsT ℓ Pt)
      ((), ((2, 512), ((2, 512), (1, 256)))) sh.1.2.1 := by
    rcases hkc : sh.1.2.1 with _ | c1 | ⟨c1, c2⟩
    · trivial
    · rw [hkc] at hkcS
      exact satG_wireTightBase_of_sat (bs := .bv512) hkcS trivial
    · rw [hkc] at hkcS
      exact ⟨satG_wireTightBase_of_sat (bs := .bv512) hkcS.1 trivial,
        satG_wireTightBase_of_sat (bs := .bv256) hkcS.2 trivial⟩
  have fCd : SatG ℓ Pt (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      ((2, 512), (1, 256)) sh.1.2.2.2.2.2 := by
    rcases hcd : sh.1.2.2.2.2.2 with _ | ⟨c1, c2⟩
    · trivial
    · rw [hcd] at hcdS
      exact ⟨satG_wireTightBase_of_sat (bs := .bv512) hcdS.1 trivial,
        satG_wireTightBase_of_sat (bs := .bv256) hcdS.2 trivial⟩
  have fSb := satG_list_mk hsbS.1 fun se hse => by
    have sse := sat_uniform_prod (hsbS.2 se hse)
    have sse1 := sat_uniform_prod sse.1
    exact satG_prod_mk
      (satG_prod_mk (satG_wireTightBase_of_sat (bs := .u64) sse1.1 trivial)
        (satG_wireTightBase_of_sat (bs := .bytes 64) sse1.2 trivial))
      (satG_wireTightBase_of_sat (bs := .u32) sse.2 trivial)
  exact satG_prod_mk
    (satG_prod_mk (satG_wireTightBase_of_sat (bs := .u64) heS trivial)
      (satG_prod_mk fKc
        (satG_prod_mk (satG_prod_mk (hv1Sat _ hv1L) (hv1Sat _ hv1R))
          (satG_prod_mk fSb
            (satG_prod_mk (satG_prod_mk (fun i => hscS.1 i) (fun i => hscS.2 i)) fCd)))))
    (satG_list_mk hwS.1 hwS.2)

/-- **Forward Bridge (`PrefixReach → SatG prefixStepShp`)**: any state `s` satisfying
`Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s` and `PrefixStateSem S ℓ b qStart u s`
(under `SetupFits32 S` and `u ≤ 2 ^ 191`) satisfies `SatG ℓ Pt _ (prefixStepShp S ℓ Pt qStart nIO u) s`. -/
theorem satG_prefixStepShp_of_reach {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart u : ℕ}
    (hS : SetupFits32 S) (hu191 : u ≤ 2 ^ 191)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hSat : Sat (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) (prefixReachShp S ℓ nIO u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) :
    SatG ℓ Pt (PrefixExecSigmaTy S ℓ Pt) (prefixStepShp S ℓ Pt qStart nIO u) s := by
  have haSid := tightAdm_sidT (ℓ := ℓ) (Pt := Pt) hS
  have haHdr : TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) :=
    tightAdm_of_bool rfl
  have haMeta : TightAdm (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)) :=
    ⟨trivial, trivial, hS.1, hS.2.1, trivial⟩
  have hNInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ qStart + 1 :=
    Nat.add_le_add_right (min_le_left _ _) 1
  have hKeyLen := hSem.1
  have hWfInst := hSem.2.1
  have hLenI := hSem.2.2.1.1
  have hLenM := hSem.2.2.1.2.1
  have hLenSh := hSem.2.2.1.2.2
  have hSemSh := hSem.2.2.2
  dsimp only [PrefixExecSigmaTy, prefixReachShp, prefixDrvWalkShp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy] at hSat
  dsimp only [PrefixExecSigmaTy, prefixStepShp, drvStepShp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy]
  have pTop := sat_prod hSat; have d0 := sat_prod pTop.1; have shL := pTop.2
  have d1 := sat_prod d0.2; have d2 := sat_prod d1.2; have d3 := sat_prod d2.2
  have d4 := sat_prod d3.2; have d5 := sat_prod d4.2
  have fMir := satG_mirStepShp_of_walk hS d0.1
  have fCorr := satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
    ⟨d1.1.1, d1.1.2⟩ hS.1
  have d2p := sat_prod d2.1
  have fRev := satG_prod_mk
    (satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
      (liftTy (ℓ := ℓ) (Pt := Pt)
        (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv))))
      ⟨d2p.1.1, d2p.1.2⟩ ⟨hS.1, hS.2.1⟩)
    (satG_wireTightShp_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
      (liftTy (ℓ := ℓ) (Pt := Pt)
        (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (CryptoVerification.E2E.Costed.FinT S.N_opk)))))
      ⟨d2p.2.1, d2p.2.2⟩ ⟨hS.1, hS.2.1, hS.2.2.1⟩)
  have fInst := satG_list_mk (le_min (hLenI.trans hNInst) d3.1.1) fun d hd => by
    have sd0 := sat_prod (d3.1.2 d hd)
    have sd1 := sat_prod sd0.2
    have sd2 := sat_prod sd1.2
    have sd3 := sat_prod sd2.2
    have sd4 := sat_prod sd3.2
    have fGs : SatG ℓ Pt (.opt (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)))
        (gsStepShp ℓ u Pt) d.2.2.2.2.2 := by
      rcases hgsOpt : d.2.2.2.2.2 with _ | gs
      · trivial
      · have hsg := sd4.2
        rw [hgsOpt] at hsg
        have hwf := hWfInst d hd gs (by simp [hgsOpt])
        exact satG_gsStepShp_of_walk hu191 hsg hwf.1 hwf.2
    exact satG_lift_prod_mk
      (satG_wireTightShp0_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
        (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) sd0.1 haSid rfl)
      (satG_lift_prod_mk
        (satG_wireTightShp0_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
          (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) sd1.1 haHdr rfl)
        (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .idKey) sd2.1 trivial)
          (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .idKey) sd3.1 trivial)
            (satG_lift_prod_mk (satG_wireTightBase_of_sat (bs := .bv256) sd4.1 trivial) fGs))))
  have fMeta := satG_list_mk (le_min (hLenM.trans hNInst) d4.1.1) fun m hm =>
    satG_wireTightShp0_of_uniform 500 (2 ^ 17) (2 * u) (2 ^ 32)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ))
      (d4.1.2 m hm) haMeta rfl
  have fSt := satG_stStepShp_of_walk hS d5.1 hKeyLen
  have fSh := satG_list_mk (le_min (hLenSh.trans hNInst) shL.1) fun sh hsh =>
    satG_sessHStepShp_of_walk (shL.2 sh hsh) (hSemSh sh hsh).1.1 (hSemSh sh hsh).1.2
  exact satG_prod_mk
    (satG_prod_mk fMir
      (satG_prod_mk fCorr
        (satG_prod_mk fRev
          (satG_prod_mk fInst
            (satG_prod_mk fMeta
              (satG_prod_mk fSt (satG_prod_mk trivial trivial)))))))
    fSh

/-! ## §3. Backward Bridge (`SatG prefixStepShp → Sat prefixReachShp`) -/

theorem sat_gsWalk_of_satG {Pt : Type} [BitCodec Pt]
    {ℓ u : ℕ} (hE191 : 4 * u + 4 ≤ 2 ^ 191)
    {gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote}
    (hsg : SatG ℓ Pt (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))
      (gsStepShp ℓ u Pt) gs) :
    Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))) gs := by
  have hgOut : ∀ g : GhostState Bytes,
      SatG ℓ Pt (.base .ghostSt) (2 ^ 20 + (4 * u + 4), 2 ^ 25) g →
      Sat (aEnc ℓ Pt) (.base .ghostSt) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g := by
    intro g hg
    dsimp only [SatG] at hg
    have hwf : GhostSnapWFW (4 * u + 4) g := by
      simpa only [Nat.add_sub_cancel_left] using (hg.2 le_rfl).2
    have h20 := ghostSnapWFW_sat_2pow20 (ℓ := ℓ) (Pt := Pt) hE191 hwf
    have h20a : (atomicSig ℓ Pt).sz .ghostSt g ≤ 2 ^ 20 := h20.1
    have h20b : (aEnc ℓ Pt .ghostSt g).length ≤ 2 ^ 25 := h20.2
    exact ⟨h20a.trans ((by norm_num : (2 : ℕ) ^ 20 ≤ 2 ^ 21).trans (Nat.le_add_left _ _)),
      h20b.trans (Nat.le_add_left (2 ^ 25) (18 * ℓ))⟩
  have hRecB_w : ((18 * ℓ + 2 ^ 25) / 9) / 32 + 1 ≤ 2 * ℓ + 2 ^ 21 := by
    calc ((18 * ℓ + 2 ^ 25) / 9) / 32 + 1
        ≤ ((9 * (2 * ℓ) + 9 * 3728271) / 9) / 32 + 1 := by
          refine Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right ?_)) 1
          rw [show 9 * (2 * ℓ) = 18 * ℓ from (Nat.mul_assoc 9 2 ℓ).symm]
          exact Nat.add_le_add_left (by norm_num) (18 * ℓ)
      _ = (2 * ℓ + 3728271) / 32 + 1 := by
          rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 8)]
      _ ≤ (32 * (2 * ℓ) + 32 * 116509) / 32 + 1 := by
          refine Nat.add_le_add_right (Nat.div_le_div_right ?_) 1
          exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 31)) (by norm_num)
      _ = 2 * ℓ + 116509 + 1 := by
          rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 31)]
      _ ≤ 2 * ℓ + 2 ^ 21 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (by norm_num) (2 * ℓ)
  have hPlain_w : ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21 := by
    calc ℓ / 32 + 1 ≤ ℓ + 1 := Nat.add_le_add_right (Nat.div_le_self ℓ 32) 1
      _ ≤ 2 * ℓ + 2 ^ 21 := Nat.add_le_add
          (Nat.le_mul_of_pos_left ℓ (Nat.zero_lt_succ 1)) (by norm_num)
  dsimp only [gsStepShp, Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy] at hsg
  dsimp only [Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy]
  have p0 := satG_lift_prod hsg; have hg0 := satG_lift_prod p0.1; have r1 := p0.2
  have p1 := satG_lift_prod r1; have r2 := p1.2
  have p2 := satG_lift_prod r2; have r3 := p2.2
  have p3 := satG_lift_prod r3; have hep := p3.1; have r4 := p3.2
  have p4 := satG_lift_prod r4; have hidx := p4.1; have r5 := p4.2
  have p5 := satG_lift_prod r5; have htL := p5.1; have r6 := p5.2
  have p6 := satG_lift_prod r6; have htr := satG_list p6.1; have r7 := p6.2
  have p7 := satG_lift_prod r7; have hch := satG_list p7.1; have r8 := p7.2
  have p8 := satG_lift_prod r8; have hcp := satG_list p8.1; have r9 := p8.2
  have p9 := satG_lift_prod r9; have hmx := satG_lift_prod p9.1; have r10 := p9.2
  have p10 := satG_lift_prod r10
  have hca := satG_list p10.1
  have hct := satG_list p10.2
  have htL' : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (.opt .nat))
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32)
        (liftTy (Pt := Pt) (.opt .nat))) gs.2.2.2.2.2.1 := by
    cases h : gs.2.2.2.2.2.1 with
    | none => trivial
    | some _ => rw [h] at htL; exact htL
  have f6 := sat_liftUniform_list_mk htr.1 fun r hr => by
    have sr0 := satG_lift_prod (htr.2 r hr)
    have sr1 := satG_lift_prod sr0.2
    have sr2 := satG_lift_prod sr1.2
    have hrp : Sat (aEnc ℓ Pt) (.base .plain) (ℓ / 32 + 1, 8 * ℓ) r.2.1 := sr1.1
    have hrb : Sat (aEnc ℓ Pt) (.base (.bytes 32))
        (((18 * ℓ + 2 ^ 25) / 9) / 32 + 1, 18 * ℓ + 2 ^ 25) r.2.2.1 := sr2.1
    exact sat_liftUniform_prod_mk sr0.1
      (sat_liftUniform_prod_mk
        ⟨hrp.1.trans hPlain_w,
         hrp.2.trans ((Nat.mul_le_mul_right ℓ (by norm_num)).trans (Nat.le_add_right _ _))⟩
        (sat_liftUniform_prod_mk ⟨hrb.1.trans hRecB_w, hrb.2⟩ trivial))
  exact sat_liftUniform_prod_mk (sat_liftUniform_prod_mk (hgOut gs.1.1 hg0.1) (hgOut gs.1.2 hg0.2))
    (sat_liftUniform_prod_mk trivial
      (sat_liftUniform_prod_mk trivial
        (sat_liftUniform_prod_mk hep
          (sat_liftUniform_prod_mk hidx
            (sat_liftUniform_prod_mk htL'
              (sat_liftUniform_prod_mk f6
                (sat_liftUniform_prod_mk (sat_liftUniform_list_mk hch.1 hch.2)
                  (sat_liftUniform_prod_mk (sat_liftUniform_list_mk hcp.1 hcp.2)
                    (sat_liftUniform_prod_mk (sat_liftUniform_prod_mk (fun i => hmx.1 i) (fun i => hmx.2 i))
                      (sat_liftUniform_prod_mk (sat_liftUniform_list_mk hca.1 hca.2)
                        (sat_liftUniform_list_mk hct.1 hct.2)))))))))))

private theorem big_wBlk_le_500 (nIO : ℕ) :
    ((9 * nIO + 2 ^ 17) / 9) / 32 + 1 ≤ nIO + 500 := by
  calc ((9 * nIO + 2 ^ 17) / 9) / 32 + 1
      ≤ ((9 * nIO + 9 * 14564) / 9) / 32 + 1 := by
        refine Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right ?_)) 1
        exact Nat.add_le_add_left (by norm_num) (9 * nIO)
    _ = (nIO + 14564) / 32 + 1 := by
        rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 8)]
    _ ≤ (32 * nIO + 32 * 456) / 32 + 1 := by
        refine Nat.add_le_add_right (Nat.div_le_div_right ?_) 1
        exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 31)) (by norm_num)
    _ = nIO + 456 + 1 := by
        rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 31)]
    _ ≤ nIO + 500 := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (by norm_num) nIO

private theorem sat_big_of_tight0 {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} (nIO u : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SatG ℓ Pt t (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17) t) v)
    (hm : noPlainMin32Ty t = true) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) t) v :=
  sat_uniform_of_wireTightShp (nIO + 500) (9 * nIO + 2 ^ 17) 0 (4 * u) (2 ^ 32)
    (big_wBlk_le_500 nIO)
    ((by norm_num : 32 ≤ 500).trans (Nat.le_add_left _ _))
    ((by norm_num : 512 ≤ 2 ^ 17).trans (Nat.le_add_left _ _))
    (Nat.zero_le (4 * u)) t hsv hm

private theorem sat_big_of_tight4u {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} (nIO u : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SatG ℓ Pt t (wireTightShp ℓ (2 ^ 32) (4 * u) (9 * nIO + 2 ^ 17) t) v)
    (hm : noPlainMin32Ty t = true) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) t) v :=
  sat_uniform_of_wireTightShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (4 * u) (2 ^ 32)
    (big_wBlk_le_500 nIO)
    ((by norm_num : 32 ≤ 500).trans (Nat.le_add_left _ _))
    ((by norm_num : 512 ≤ 2 ^ 17).trans (Nat.le_add_left _ _))
    le_rfl t hsv hm

theorem sat_stWalk_of_satG {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO u : ℕ}
    {st : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)).denote}
    (hst : SatG ℓ Pt
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))
      (stStepShp S ℓ nIO u Pt) st) :
    Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))
      (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S))) st := by
  dsimp only [stStepShp, initEntryStepShp, respEntryStepShp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy] at hst
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy]
  have p0 := satG_lift_prod hst; have r1 := p0.2
  have p1 := satG_lift_prod r1; have hs1 := satG_list p1.1; have r2 := p1.2
  have p2 := satG_lift_prod r2; have hs2 := satG_list p2.1; have r3 := p2.2
  have p3 := satG_lift_prod r3; have hs3 := satG_list p3.1; have r4 := p3.2
  have p4 := satG_lift_prod r4; have hs4 := satG_list p4.1; have r5 := p4.2
  have p5 := satG_lift_prod r5; have hs5 := satG_list p5.1; have r6 := p5.2
  have p6 := satG_lift_prod r6; have hs6 := satG_list p6.1; have r7 := p6.2
  have p7 := satG_lift_prod r7; have hs7 := satG_list p7.1; have r8 := p7.2
  have p8 := satG_lift_prod r8; have hs8 := p8.1; have r9 := p8.2
  have p9 := satG_lift_prod r9; have hs9 := p9.1; have hs10 := satG_list p9.2
  have f1 := sat_liftUniform_list_mk hs1.1 fun e he => by
    have se0 := satG_lift_prod (hs1.2 e he)
    have se1 := satG_lift_prod se0.2
    have se2 := satG_lift_prod se1.2
    have se3 := satG_lift_prod se2.2
    have se4 := satG_lift_prod se3.2
    have hikBig : SatG ℓ Pt (.base (.pbytes 32))
        (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)) e.2.2.1 :=
      satG_mono (.base (.pbytes 32)) _ _ e.2.2.1
        (wireTightBaseShp_mono (Nat.le_add_left _ _) (.pbytes 32)) se2.1
    exact sat_liftUniform_prod_mk se0.1
      (sat_liftUniform_prod_mk (sat_big_of_tight0 nIO u (.base (.pbytes 32)) se1.1 rfl)
        (sat_liftUniform_prod_mk (sat_big_of_tight0 nIO u (.base (.pbytes 32)) hikBig rfl)
          (sat_liftUniform_prod_mk (sat_big_of_tight0 nIO u (.base (.pbytes 32)) se3.1 rfl)
            (sat_liftUniform_prod_mk (sat_big_of_tight0 nIO u (.base (.pbytes 32)) se4.1 rfl)
              trivial))))
  have f2 := sat_liftUniform_list_mk hs2.1 fun e he => by
    have se := satG_lift_prod (hs2.2 e he)
    exact sat_liftUniform_prod_mk se.1
      (sat_big_of_tight0 nIO u
        (liftTy (ℓ := ℓ) (Pt := Pt)
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy)
        se.2 rfl)
  have f3 := sat_liftUniform_list_mk hs3.1 fun e he => by
    have se := satG_lift_prod (hs3.2 e he)
    exact sat_liftUniform_prod_mk se.1
      (sat_big_of_tight0 nIO u
        (liftTy (ℓ := ℓ) (Pt := Pt)
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy)
        se.2 rfl)
  have f4 := sat_liftUniform_list_mk hs4.1 fun e he =>
    sat_big_of_tight0 nIO u
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S))
      (hs4.2 e he) rfl
  have f5 := sat_liftUniform_list_mk hs5.1 fun e he =>
    sat_big_of_tight0 nIO u
      (liftTy (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))
      (hs5.2 e he) rfl
  have f6 := sat_liftUniform_list_mk (wC := nIO + 500) (bC := 9 * nIO + 2 ^ 17) hs6.1 hs6.2
  have f7 := sat_liftUniform_list_mk (wC := nIO + 500) (bC := 9 * nIO + 2 ^ 17) hs7.1 hs7.2
  have f8 := sat_big_of_tight4u nIO u
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod .nat (.prod
      CryptoVerification.E2E.Costed.PU32 (.prod CryptoVerification.E2E.Costed.PU32
        (CryptoVerification.E2E.Costed.PB 32))))))
    hs8 rfl
  have f9 := sat_big_of_tight4u nIO u
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod
      (CryptoVerification.E2E.Costed.PB 192) CryptoVerification.E2E.Costed.drKeyT)))
    hs9 rfl
  have f10 := sat_liftUniform_list_mk hs10.1 fun e he => by
    have se := satG_lift_prod (hs10.2 e he)
    exact sat_liftUniform_prod_mk
      (sat_big_of_tight0 nIO u (.base (.pbytes 32)) se.1 rfl)
      (sat_big_of_tight0 nIO u (.base (.pbytes 32)) se.2 rfl)
  exact sat_liftUniform_prod_mk trivial
    (sat_liftUniform_prod_mk f1
      (sat_liftUniform_prod_mk f2
        (sat_liftUniform_prod_mk f3
          (sat_liftUniform_prod_mk f4
            (sat_liftUniform_prod_mk f5
              (sat_liftUniform_prod_mk f6
                (sat_liftUniform_prod_mk f7
                  (sat_liftUniform_prod_mk f8
                    (sat_liftUniform_prod_mk f9 f10)))))))))

private theorem sat_trBase_of_le {Pt : Type} [BitCodec Pt] {ℓ w₀ b₀ : ℕ}
    {bs : AtomicSort} {x : (atomicSig ℓ Pt).den bs}
    (hx : Sat (aEnc ℓ Pt) (.base bs) (w₀, b₀) x)
    (hw : w₀ ≤ 2 * ℓ + 130000) (hb : b₀ ≤ 18 * ℓ + 2 ^ 21) :
    Sat (aEnc ℓ Pt) (.base bs) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨hx.1.trans hw, hx.2.trans hb⟩

theorem sat_sessHWalk_of_satG {Pt : Type} [BitCodec Pt]
    {ℓ u : ℕ}
    {sh : (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote}
    (hss : SatG ℓ Pt (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)
      (sessHStepShp ℓ u Pt) sh) :
    Sat (aEnc ℓ Pt) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)
      (prefixSessHWalkShp ℓ u) sh := by
  have hwC : ∀ {c : ℕ}, c ≤ 130000 → c ≤ 2 * ℓ + 130000 :=
    fun hc => hc.trans (Nat.le_add_left _ _)
  have hbC : ∀ {c : ℕ}, c ≤ 2 ^ 21 → c ≤ 18 * ℓ + 2 ^ 21 :=
    fun hc => hc.trans (Nat.le_add_left _ _)
  have hSentW : ((18 * ℓ + 2 ^ 21) / 9) / 64 + 1 ≤ 2 * ℓ + 130000 := by
    calc ((18 * ℓ + 2 ^ 21) / 9) / 64 + 1
        ≤ ((9 * (2 * ℓ) + 9 * 233017) / 9) / 64 + 1 := by
          refine Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right ?_)) 1
          rw [show 9 * (2 * ℓ) = 18 * ℓ from (Nat.mul_assoc 9 2 ℓ).symm]
          exact Nat.add_le_add_left (by norm_num) (18 * ℓ)
      _ = (2 * ℓ + 233017) / 64 + 1 := by
          rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 8)]
      _ ≤ (64 * (2 * ℓ) + 64 * 3641) / 64 + 1 := by
          refine Nat.add_le_add_right (Nat.div_le_div_right ?_) 1
          exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 63)) (by norm_num)
      _ = 2 * ℓ + 3641 + 1 := by
          rw [← Nat.mul_add, Nat.mul_div_right _ (Nat.zero_lt_succ 63)]
      _ ≤ 2 * ℓ + 130000 := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (by norm_num) (2 * ℓ)
  dsimp only [sessHStepShp, Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemSessionTrackT,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemTrackT] at hss
  dsimp only [prefixSessHWalkShp, Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemSessionTrackT,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemTrackT]
  have pTop := satG_prod hss; have trG := pTop.1; have hwG := satG_list pTop.2
  have t0 := satG_prod trG; have heG := t0.1; have t1 := satG_prod t0.2
  have hkcG := t1.1; have t2 := satG_prod t1.2
  have hv1G := satG_prod t2.1; have t3 := satG_prod t2.2
  have hsbG := satG_list t3.1; have t4 := satG_prod t3.2
  have hscG := satG_prod t4.1; have hcdG := t4.2
  have fKc : Sat (aEnc ℓ Pt) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemCoinsT ℓ Pt)
      (prefixUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) (2 * u) (2 * u + 2 ^ 32)
        (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemCoinsT ℓ Pt)) sh.1.2.1 := by
    rcases hkc : sh.1.2.1 with _ | c1 | ⟨c1, c2⟩
    · trivial
    · rw [hkc] at hkcG
      exact sat_trBase_of_le (bs := .bv512) (w₀ := 2) (b₀ := 512) hkcG
        (hwC (by norm_num)) (hbC (by norm_num))
    · rw [hkc] at hkcG
      exact ⟨sat_trBase_of_le (bs := .bv512) (w₀ := 2) (b₀ := 512) hkcG.1
          (hwC (by norm_num)) (hbC (by norm_num)),
        sat_trBase_of_le (bs := .bv256) (w₀ := 1) (b₀ := 256) hkcG.2
          (hwC (by norm_num)) (hbC (by norm_num))⟩
  have fCd : Sat (aEnc ℓ Pt) (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
      (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))
      (prefixUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) (2 * u) (2 * u + 2 ^ 32)
        (.opt (.prod (_root_.ReductionDsl.BV512 (ℓ := ℓ) (Pt := Pt))
          (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))))) sh.1.2.2.2.2.2 := by
    rcases hcd : sh.1.2.2.2.2.2 with _ | ⟨c1, c2⟩
    · trivial
    · rw [hcd] at hcdG
      exact ⟨sat_trBase_of_le (bs := .bv512) (w₀ := 2) (b₀ := 512) hcdG.1
          (hwC (by norm_num)) (hbC (by norm_num)),
        sat_trBase_of_le (bs := .bv256) (w₀ := 1) (b₀ := 256) hcdG.2
          (hwC (by norm_num)) (hbC (by norm_num))⟩
  have fSb : Sat (aEnc ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemSentEntryT ℓ Pt))
      (prefixUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) (2 * u) (2 * u + 2 ^ 32)
        (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemSentEntryT ℓ Pt))) sh.1.2.2.2.1 :=
    ⟨hsbG.1, fun se hse => by
      have sse := satG_prod (hsbG.2 se hse)
      have sse1 := satG_prod sse.1
      exact sat_uniform_prod_mk
        (sat_uniform_prod_mk
          (sat_trBase_of_le (bs := .u64) (w₀ := 1) (b₀ := 64) sse1.1
            (hwC (by norm_num)) (hbC (by norm_num)))
          (sat_trBase_of_le (bs := .bytes 64) (w₀ := ((18 * ℓ + 2 ^ 21) / 9) / 64 + 1)
            (b₀ := 18 * ℓ + 2 ^ 21) sse1.2 hSentW le_rfl))
        (sat_trBase_of_le (bs := .u32) (w₀ := 1) (b₀ := 32) sse.2
          (hwC (by norm_num)) (hbC (by norm_num)))⟩
  exact sat_prod_mk
    (sat_uniform_prod_mk
      (sat_trBase_of_le (bs := .u64) (w₀ := 1) (b₀ := 64) heG
        (hwC (by norm_num)) (hbC (by norm_num)))
      (sat_uniform_prod_mk fKc
        (sat_uniform_prod_mk
          (sat_uniform_prod_mk
            (sat_trBase_of_le (bs := .bytes 32) (w₀ := 7737) (b₀ := 2 ^ 21) hv1G.1
              (hwC (by norm_num)) (hbC le_rfl))
            (sat_trBase_of_le (bs := .bytes 32) (w₀ := 7737) (b₀ := 2 ^ 21) hv1G.2
              (hwC (by norm_num)) (hbC le_rfl)))
          (sat_uniform_prod_mk fSb
            (sat_uniform_prod_mk
              (sat_uniform_prod_mk (fun i => hscG.1 i) (fun i => hscG.2 i))
              fCd)))))
    ⟨hwG.1, hwG.2⟩

private theorem sat_small_of_tight0 {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} (u : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SatG ℓ Pt t (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) t) v)
    (hm : noPlainMin32Ty t = true) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t) v :=
  sat_uniform_of_wireTightShp 500 (2 ^ 17) 0 (2 * u) (2 ^ 32)
    (by norm_num) (by norm_num) (by norm_num) (Nat.zero_le (2 * u)) t hsv hm

private theorem sat_big2u_of_tight0 {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} (nIO u : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SatG ℓ Pt t (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17) t) v)
    (hm : noPlainMin32Ty t = true) :
    Sat (aEnc ℓ Pt) t (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (2 * u) (2 ^ 32) t) v :=
  sat_uniform_of_wireTightShp (nIO + 500) (9 * nIO + 2 ^ 17) 0 (2 * u) (2 ^ 32)
    (big_wBlk_le_500 nIO)
    ((by norm_num : 32 ≤ 500).trans (Nat.le_add_left _ _))
    ((by norm_num : 512 ≤ 2 ^ 17).trans (Nat.le_add_left _ _))
    (Nat.zero_le (2 * u)) t hsv hm

/-- **Backward Bridge (`SatG prefixStepShp → Sat prefixReachShp`)**: any state `s` satisfying
`SatG ℓ Pt _ (prefixStepShp S ℓ Pt qStart nIO u) s` (with `4 * u + 4 ≤ 2 ^ 191`) satisfies the
min-free walker shape `Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s`. -/
theorem sat_prefixReachShp_of_satG {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qStart nIO u : ℕ}
    (hE191 : 4 * u + 4 ≤ 2 ^ 191)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hs : SatG ℓ Pt (PrefixExecSigmaTy S ℓ Pt) (prefixStepShp S ℓ Pt qStart nIO u) s) :
    Sat (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) (prefixReachShp S ℓ nIO u) s := by
  have h2_500 : (2 : ℕ) ≤ 500 := by norm_num
  have h1_500 : (1 : ℕ) ≤ 500 := by norm_num
  have h256_17 : (256 : ℕ) ≤ 2 ^ 17 := by norm_num
  dsimp only [PrefixExecSigmaTy, prefixStepShp, drvStepShp, mirStepShp, mirSendElShp, instElStepShp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy] at hs
  dsimp only [PrefixExecSigmaTy, prefixReachShp, prefixDrvWalkShp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy]
  have pTop := satG_prod hs; have d0 := satG_prod pTop.1; have shG := satG_list pTop.2
  have m0 := satG_lift_prod d0.1; have m1 := satG_lift_prod m0.2; have m2 := satG_lift_prod m1.2
  have hm0 := satG_list m0.1; have hm1 := satG_list m1.1; have hm2 := satG_list m2.1
  have hm3 := satG_list m2.2
  have d1 := satG_prod d0.2; have d2 := satG_prod d1.2; have d3 := satG_prod d2.2
  have d4 := satG_prod d3.2; have d5 := satG_prod d4.2
  have hcG := satG_list d1.1
  have d2p := satG_prod d2.1; have hrG := satG_list d2p.1; have hcoG := satG_list d2p.2
  have hiG := satG_list d3.1; have hmtG := satG_list d4.1
  have fMir := sat_prod_mk
    (sat_list_mk hm0.1 fun x hx => sat_small_of_tight0 u
      (liftTy (ℓ := ℓ) (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S))
      (hm0.2 x hx) rfl)
    (sat_prod_mk
      (sat_list_mk hm1.1 fun x hx => sat_small_of_tight0 u
        (liftTy (ℓ := ℓ) (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBundleEntryTy S))
        (hm1.2 x hx) rfl)
      (sat_prod_mk
        (sat_list_mk hm2.1 fun x hx => sat_small_of_tight0 u
          (liftTy (ℓ := ℓ) (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorOpkEntryTy S))
          (hm2.2 x hx) rfl)
        (sat_list_mk hm3.1 fun x hx => by
          have sx := satG_lift_prod (hm3.2 x hx)
          have sx2 := satG_lift_prod sx.2
          exact sat_prod_mk
            (sat_small_of_tight0 u
              (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) sx.1 rfl)
            (sat_prod_mk
              (sat_big2u_of_tight0 nIO u
                (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT) sx2.1 rfl)
              (sat_small_of_tight0 u
                (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) sx2.2 rfl)))))
  have fCorr : Sat (aEnc ℓ Pt)
      (liftTy (ℓ := ℓ) (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
      (2 * u, prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
        (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_id)))
      s.1.2.1 :=
    ⟨hcG.1, fun x hx => sat_small_of_tight0 u
      (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.FinT S.N_id))
      (hcG.2 x hx) rfl⟩
  have fRev : Sat (aEnc ℓ Pt)
      (liftTy (ℓ := ℓ) (Pt := Pt)
        (.prod (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)))
          (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
              (CryptoVerification.E2E.Costed.FinT S.N_opk))))))
      ((2 * u, prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
          (liftTy (ℓ := ℓ) (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)))),
       (2 * u, prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
          (liftTy (ℓ := ℓ) (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
              (CryptoVerification.E2E.Costed.FinT S.N_opk))))))
      s.1.2.2.1 :=
    sat_prod_mk
      ⟨hrG.1, fun x hx => sat_small_of_tight0 u
        (liftTy (ℓ := ℓ) (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))
        (hrG.2 x hx) rfl⟩
      ⟨hcoG.1, fun x hx => sat_small_of_tight0 u
        (liftTy (ℓ := ℓ) (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (CryptoVerification.E2E.Costed.FinT S.N_opk))))
        (hcoG.2 x hx) rfl⟩
  have fInst : Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)))
      (u, (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) _,
        (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) _,
          (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) _,
            (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) _,
              (prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) _,
                prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) _))))))
      s.1.2.2.2.1 :=
    ⟨hiG.1.trans (Nat.min_le_right _ _), fun d hd => by
      have sd0 := satG_lift_prod (hiG.2 d hd)
      have sd1 := satG_lift_prod sd0.2
      have sd2 := satG_lift_prod sd1.2
      have sd3 := satG_lift_prod sd2.2
      have sd4 := satG_lift_prod sd3.2
      have fGs : Sat (aEnc ℓ Pt)
          (liftTy (Pt := Pt) (.opt (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)))
          (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32)
            (liftTy (Pt := Pt) (.opt (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ))))
          d.2.2.2.2.2 := by
        rcases hgsOpt : d.2.2.2.2.2 with _ | gs
        · trivial
        · have hsg := sd4.2
          rw [hgsOpt] at hsg
          exact sat_gsWalk_of_satG hE191 hsg
      exact sat_prod_mk
        (sat_small_of_tight0 u
          (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) sd0.1 rfl)
        (sat_prod_mk
          (sat_small_of_tight0 u
            (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT) sd1.1 rfl)
          (sat_prod_mk ⟨sd2.1.1.trans h2_500, sd2.1.2.trans h256_17⟩
            (sat_prod_mk ⟨sd3.1.1.trans h2_500, sd3.1.2.trans h256_17⟩
              (sat_prod_mk ⟨sd4.1.1.trans h1_500, sd4.1.2.trans h256_17⟩ fGs))))⟩
  have fMeta : Sat (aEnc ℓ Pt)
      (liftTy (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)))
      (u, prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)))
      s.1.2.2.2.2.1 :=
    ⟨hmtG.1.trans (Nat.min_le_right _ _), fun m hm =>
      sat_small_of_tight0 u
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ))
        (hmtG.2 m hm) rfl⟩
  have fSt := sat_stWalk_of_satG d5.1
  have fSh : Sat (aEnc ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))
      (u, prefixSessHWalkShp ℓ u) s.2 :=
    ⟨shG.1.trans (Nat.min_le_right _ _), fun sh hsh => sat_sessHWalk_of_satG (shG.2 sh hsh)⟩
  exact sat_prod_mk
    (sat_prod_mk fMir
      (sat_prod_mk fCorr
        (sat_prod_mk fRev
          (sat_prod_mk fInst
            (sat_prod_mk fMeta
              (sat_prod_mk fSt (sat_prod_mk trivial trivial)))))))
    fSh

end BridgePart

section SubCPart

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndIkB bndOpkB bndPqB bndSpkB eAny eCaseOpt
  eFind eLet ext_refl_wk ext_step_wk hdrEkA hdrIkA hdrPqId hdrSpkId optMapE v)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eInstMetaTy e2eMirrorBaseTy e2eMirrorBundleEntryTy
  e2eMirrorOpkEntryTy e2eMirrorPrinEntryTy e2eModelInstTy prepStartSpkE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvSetInstsAndMetaE extractDrKey32E
  extractSpkSk32E finishStartSlotE finishStartSpkGenE initFixedSpkAliceE initFixedSpkBobE
  initFixedSpkGsE)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkC sampleBv256C)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS
  sokPre_e2e_and sokPre_e2e_anyB sokPre_e2e_caseOpt sokPre_e2e_findB sokPre_e2e_fst sokPre_e2e_ite
  sokPre_e2e_letE sokPre_e2e_not sokPre_e2e_pair sokPre_e2e_snd sokPre_e2e_some
  sokPre_initKemFailSessionTrackE2EE sokPre_listSnocE sokPre_sess_bind sokPre_sess_caseOpt
  sokPre_snocAtomicE sokPre_var)

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (BV256 Expr Ty atomicE2EOps atomicSig e2eSessionTargetIface sidT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Shp le_refl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre sokPre_bind
  sokPre_lift1Comp sokPre_mono sokPre_ret_caseOpt sokPre_ret_pair sokPre_sample_e2e_aux)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  drvStepShp drvStepShp_mono gsStepShp instElStepShp kiRespShp mirSendElShp mirStepShp prefixStepShp
  sessHStepShp sessHStepShp_mono shp_zero_le sokPre_ret_fst sokPre_ret_snd wireTightBaseShp
  wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2 (sokPre_drvSetStE)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB (sokPre_auxSidEqE
  sokPre_e2e_bool sokPre_e2e_eqN sokPre_reprSidEqE)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB2 (sokPre_pqxdhRevealSpkStepC
  sokPre_pqxdhTestStepC)

section SOKHeadroom
variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

private theorem sokPre_guardFindBundleE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nBundles u : ℕ}
    {bundlesE : E2EExprS ℓ MP Γ
      (.list (e2eMirrorBundleEntryTy S))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hnB : nBundles ≤ b.q_total)
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bundlesE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorBundleEntryTy S)))))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE nBundles bundlesE bndE hdrE)))
      (show Shp (.opt (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))) from ((32, 66), (32, 66))) := by
  have hSrecv := H.hS_recv; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE
  dsimp only [eLet, optMapE, eCaseOpt, eFind, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk,
    ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hb (sokPre_e2e_pair hbnd hhdr)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
      (liftTy (Pt := Pt) (e2eMirrorBundleEntryTy S)))
    (sokPre_e2e_findB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorBundleEntryTy S))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (sokPre_e2e_and
        (sokPre_e2e_and
          (sokPre_e2e_and
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndSpkB; e2e_lin_tac) trivial)
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndPqB; e2e_lin_tac) trivial))
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold hdrSpkId; e2e_lin_tac) trivial))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold hdrPqId; e2e_lin_tac) trivial))
      (le_refl _ _))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
    (sokPre_e2e_some (by e2e_proj_tac))

set_option maxHeartbeats 1600000 in
private theorem sokPre_bhBaseOpkOkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nOpks u : ℕ}
    {dsE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnO : nOpks ≤ b.q_total)
    (hds : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dsE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE nOpks dsE uE jE bndE))) () := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE
  dsimp only [eLet, eCaseOpt, eAny, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, bndOpkB, v,
    Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd hds)))
      (sokPre_e2e_pair huE (sokPre_e2e_pair hjE
        (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hbnd)))))))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac) (sokPre_e2e_bool true) ?_
  refine sokPre_e2e_anyB
    (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
      (liftTy (Pt := Pt) (.list (e2eMirrorOpkEntryTy S))))
    (H.fits_linear (by omega)) (by e2e_proj_tac) ?_
  exact sokPre_e2e_and
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_e2e_and
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
      (sokPre_e2e_eqN
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (le_refl _ _))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (le_refl _ _))))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

private theorem sokPre_guardCheckPrinOpkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nPrins nOpks u : ℕ}
    {baseE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {ujE : E2EExprS ℓ MP Γ
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnP : nPrins ≤ b.q_total) (hnO : nOpks ≤ b.q_total)
    (hbase : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) baseE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (huj : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ujE)) ((32, 66), (32, 66)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE nPrins nOpks baseE ujE bndE))) () := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, v, Ext.wk, Ext.refl,
    Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hbase (sokPre_e2e_pair huj hbnd)) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_anyB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndIkB; e2e_lin_tac) trivial)))
    (sokPre_bhBaseOpkOkE MP H hcap8ℓ hcapFit hnO
      (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))

private theorem sokPre_guardCorrOkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nCorr u : ℕ}
    {corrE : E2EExprS ℓ MP Γ
      (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnC : nCorr ≤ b.q_total)
    (hc : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) corrE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE nCorr corrE uE bndE))) () := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE
  dsimp only [eLet, eCaseOpt, eAny, bndOpkB, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair hc (sokPre_e2e_pair huE
      (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hbnd))))))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac)
    (sokPre_e2e_not (sokPre_e2e_anyB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))
    (sokPre_e2e_bool true)

private theorem sokPre_guardOpkAvailableE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nCons u : ℕ}
    {metaE : E2EExprS ℓ MP Γ
      (.list (e2eInstMetaTy S ℓ))}
    {consE : E2EExprS ℓ MP Γ
      (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
          (CryptoVerification.E2E.Costed.FinT S.N_opk))))}
    {ujE : E2EExprS ℓ MP Γ
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hqSt : qSt ≤ qStart) (hnC : nCons ≤ b.q_total)
    (hm : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) metaE))
      (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hco : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) consE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (CryptoVerification.E2E.Costed.FinT S.N_opk)))))))
    (huj : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ujE)) ((32, 66), (32, 66)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE qSt nCons metaE consE ujE bndE))) () := by
  have _hSid := H.hS_id; have _hSrecv := H.hS_recv; have _hSopk := H.hS_opk
  have _hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE
  dsimp only [eLet, eCaseOpt, eAny, bndOpkB, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair hm (sokPre_e2e_pair hco (sokPre_e2e_pair huj
      (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hbnd)))))))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac)
    (sokPre_e2e_bool true)
    (sokPre_e2e_and
      (sokPre_e2e_not (sokPre_e2e_anyB
        (Sl := (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
          (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
        (H.fits_linear (by omega)) (by e2e_proj_tac)
        (sokPre_e2e_and
          (sokPre_e2e_and
            (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_id))
              (by e2e_proj_tac)
              (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
            (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_recv))
              (by e2e_proj_tac)
              (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))
          (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) .pu32)
            (by e2e_proj_tac)
            (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))))
      (sokPre_e2e_not (sokPre_e2e_anyB
        (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
          (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
              (CryptoVerification.E2E.Costed.FinT S.N_opk))))))
        (H.fits_linear (by omega)) (by e2e_proj_tac)
        (sokPre_e2e_and
          (sokPre_e2e_and
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
private theorem sokPre_bhE2EGuardE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nPrins nBundles nOpks nSends u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    let guardOutShp : Shp (liftTy (Pt := Pt) (.opt (.prod CryptoVerification.E2E.Costed.hdrT
        (.prod CryptoVerification.E2E.Costed.bundleT
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)))))) :=
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
       (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT),
        ((32, 66), (32, 66))))
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE qSt nPrins nBundles nOpks nSends σE sidE)))
      guardOutShp := by
  intro guardOutShp
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE
  dsimp only [eLet, eCaseOpt, eAny, eFind, v, Ext.wk,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hsid) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_anyB (Sl := (min (qStart + 1) u, instElStepShp S ℓ u Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (sokPre_reprSidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := mirSendElShp S ℓ (sessionIOBound ℓ qep n) Pt)
    (sokPre_e2e_findB (Sl := (2 * u, mirSendElShp S ℓ (sessionIOBound ℓ qep n) Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (sokPre_reprSidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
      (le_refl _ _))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_anyB (Sl := (min (qStart + 1) u, instElStepShp S ℓ u Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold hdrEkA; e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_caseOpt (Sa := ((32, 66), (32, 66)))
    (sokPre_guardFindBundleE MP H hcap8ℓ hcapFit hnB
      (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_guardCheckPrinOpkE MP H hcap8ℓ hcapFit hnP hnO
          (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))
        (sokPre_guardOpkAvailableE MP H hcap8ℓ hcapFit hqSt hnP
          (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)))
      (sokPre_guardCorrOkE MP H hcap8ℓ hcapFit hnP
        (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_e2e_some (sokPre_e2e_pair (by e2e_proj_tac)
      (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac))))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp))

private theorem sokPre_guardFindBundleE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nBundles u : ℕ}
    {bundlesE : E2EExprS ℓ MP Γ
      (.list (e2eMirrorBundleEntryTy S))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    {hdrE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.hdrT}
    (hnB : nBundles ≤ b.q_total)
    (hb : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bundlesE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorBundleEntryTy S)))))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)))
    (hhdr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) hdrE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE nBundles bundlesE bndE hdrE)))
      (show Shp (.opt (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))) from ((32, 66), (32, 66))) := by
  have hSrecv := H.hS_recv; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardFindBundleE
  dsimp only [eLet, optMapE, eCaseOpt, eFind, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk,
    ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hb (sokPre_e2e_pair hbnd hhdr)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
      (liftTy (Pt := Pt) (e2eMirrorBundleEntryTy S)))
    (sokPre_e2e_findB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorBundleEntryTy S))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (sokPre_e2e_and
        (sokPre_e2e_and
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndSpkB; e2e_lin_tac) trivial)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndPqB; e2e_lin_tac) trivial))
        (sokPre_e2e_and
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold hdrSpkId; e2e_lin_tac) trivial)
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold hdrPqId; e2e_lin_tac) trivial)))
      (le_refl _ _))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
    (sokPre_e2e_some (by e2e_proj_tac))

set_option maxHeartbeats 1600000 in
private theorem sokPre_bhBaseOpkOkE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nOpks u : ℕ}
    {dsE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnO : nOpks ≤ b.q_total)
    (hds : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) dsE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hjE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) jE)) (32, 66))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE nOpks dsE uE jE bndE))) () := by
  have hSid := H.hS_id; have hSrecv := H.hS_recv; have hSopk := H.hS_opk; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhBaseOpkOkE
  dsimp only [eLet, eCaseOpt, eAny, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbOpks, bndOpkB, v,
    Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hds (sokPre_e2e_pair huE (sokPre_e2e_pair hjE hbnd))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac) (sokPre_e2e_bool true) ?_
  refine sokPre_e2e_anyB
    (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
      (liftTy (Pt := Pt) (.list (e2eMirrorOpkEntryTy S))))
    (H.fits_linear (by omega)) (by e2e_proj_tac) ?_
  exact sokPre_e2e_and
    (sokPre_e2e_and
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (sokPre_e2e_and
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (sokPre_e2e_eqN
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (le_refl _ _))
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (le_refl _ _))))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))

private theorem sokPre_guardCheckPrinOpkE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nPrins nOpks u : ℕ}
    {baseE : E2EExprS ℓ MP Γ
      (e2eMirrorBaseTy S ℓ)}
    {ujE : E2EExprS ℓ MP Γ
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnP : nPrins ≤ b.q_total) (hnO : nOpks ≤ b.q_total)
    (hbase : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) baseE))
      (mirStepShp S ℓ (sessionIOBound ℓ qep n) u Pt))
    (huj : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ujE)) ((32, 66), (32, 66)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE nPrins nOpks baseE ujE bndE))) () := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCheckPrinOpkE
  dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.mbPrins, v, Ext.wk, Ext.refl,
    Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hbase (sokPre_e2e_pair huj hbnd)) ?_
  refine sokPre_e2e_and
    (sokPre_e2e_anyB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (sokPre_e2e_and
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold bndIkB; e2e_lin_tac) trivial)))
    (sokPre_bhBaseOpkOkE_aux MP H hcap8ℓ hcapFit hnO
      (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))

private theorem sokPre_guardCorrOkE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nCorr u : ℕ}
    {corrE : E2EExprS ℓ MP Γ
      (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    {uE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hnC : nCorr ≤ b.q_total)
    (hc : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) corrE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))))
    (huE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) uE)) (32, 66))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCorrOkE nCorr corrE uE bndE))) () := by
  have hSid := H.hS_id; have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardCorrOkE
  dsimp only [eLet, eCaseOpt, eAny, bndOpkB, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair hc (sokPre_e2e_pair huE
      (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hbnd))))))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac)
    (sokPre_e2e_not (sokPre_e2e_anyB
      (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id))))
      (H.fits_linear (by omega)) (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))
    (sokPre_e2e_bool true)

private theorem sokPre_guardOpkAvailableE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nCons u : ℕ}
    {metaE : E2EExprS ℓ MP Γ
      (.list (e2eInstMetaTy S ℓ))}
    {consE : E2EExprS ℓ MP Γ
      (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
          (CryptoVerification.E2E.Costed.FinT S.N_opk))))}
    {ujE : E2EExprS ℓ MP Γ
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))}
    {bndE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.bundleT}
    (hqSt : qSt ≤ qStart) (hnC : nCons ≤ b.q_total)
    (hm : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) metaE))
      (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
        (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
    (hco : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) consE))
      (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
        (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (CryptoVerification.E2E.Costed.FinT S.N_opk)))))))
    (huj : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) ujE)) ((32, 66), (32, 66)))
    (hbnd : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bndE))
      (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
        (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE qSt nCons metaE consE ujE bndE))) () := by
  have _hSid := H.hS_id; have _hSrecv := H.hS_recv; have _hSopk := H.hS_opk
  have _hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.guardOpkAvailableE
  dsimp only [eLet, eCaseOpt, eAny, bndOpkB, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespPrin,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imOpkId]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair hm (sokPre_e2e_pair hco (sokPre_e2e_pair huj
      (sokPre_e2e_fst (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd (sokPre_e2e_snd hbnd)))))))) ?_
  refine sokPre_e2e_caseOpt
    (Sa := (wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) .pu32,
      wireTightBaseShp ℓ (9 * sessionIOBound ℓ qep n + 2 ^ 17) (.pbytes 32)))
    (by e2e_proj_tac)
    (sokPre_e2e_bool true)
    (sokPre_e2e_and
      (sokPre_e2e_not (sokPre_e2e_anyB
        (Sl := (min (qStart + 1) u, wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
          (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ))))
        (H.fits_linear (by omega)) (by e2e_proj_tac)
        (sokPre_e2e_and
          (sokPre_e2e_and
            (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_id))
              (by e2e_proj_tac)
              (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
            (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) (.fin S.N_recv))
              (by e2e_proj_tac)
              (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))
          (sokPre_e2e_caseOpt (Sa := wireTightBaseShp ℓ (2 ^ 17) .pu32)
            (by e2e_proj_tac)
            (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))))
      (sokPre_e2e_not (sokPre_e2e_anyB
        (Sl := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
          (liftTy (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
              (CryptoVerification.E2E.Costed.FinT S.N_opk))))))
        (H.fits_linear (by omega)) (by e2e_proj_tac)
        (sokPre_e2e_and
          (sokPre_e2e_and
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
            (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
private theorem sokPre_bhE2EGuardE_aux
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nPrins nBundles nOpks nSends u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    let guardOutShp : Shp (liftTy (Pt := Pt) (.opt (.prod CryptoVerification.E2E.Costed.hdrT
        (.prod CryptoVerification.E2E.Costed.bundleT
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)))))) :=
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
       (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
          (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT),
        ((32, 66), (32, 66))))
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE qSt nPrins nBundles nOpks nSends σE sidE)))
      guardOutShp := by
  intro guardOutShp
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhE2EGuardE
  dsimp only [eLet, eCaseOpt, eAny, eFind, v, Ext.wk,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvConsumedOpks]
  refine sokPre_e2e_letE (sokPre_e2e_pair hσ hsid) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_anyB (Sl := (min (qStart + 1) u, instElStepShp S ℓ u Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (sokPre_auxSidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_caseOpt
    (Sa := mirSendElShp S ℓ (sessionIOBound ℓ qep n) Pt)
    (sokPre_e2e_findB (Sl := (2 * u, mirSendElShp S ℓ (sessionIOBound ℓ qep n) Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (sokPre_auxSidEqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac))
      (le_refl _ _))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_anyB (Sl := (min (qStart + 1) u, instElStepShp S ℓ u Pt))
      (H.fits_linear (by omega))
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold hdrEkA; e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_caseOpt (Sa := ((32, 66), (32, 66)))
    (sokPre_guardFindBundleE_aux MP H hcap8ℓ hcapFit hnB
      (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp)) ?_
  refine sokPre_e2e_ite
    (sokPre_e2e_and
      (sokPre_e2e_and
        (sokPre_guardCheckPrinOpkE_aux MP H hcap8ℓ hcapFit hnP hnO
          (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac))
        (sokPre_guardOpkAvailableE_aux MP H hcap8ℓ hcapFit hqSt hnP
          (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)))
      (sokPre_guardCorrOkE_aux MP H hcap8ℓ hcapFit hnP
        (by e2e_proj_tac) (by e2e_proj_tac) (by e2e_proj_tac)))
    (sokPre_e2e_some (sokPre_e2e_pair (by e2e_proj_tac)
      (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac))))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ guardOutShp))

private theorem sokPre_prepStartSpkE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nPrins nBundles nOpks nSends u : ℕ}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (prepStartSpkE qSt nPrins nBundles nOpks nSends σE sidE)))
      (show Shp (.opt (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv))))
        from ((32, 66), (32, 66))) := by
  unfold prepStartSpkE
  dsimp only [optMapE, eCaseOpt]
  refine sokPre_e2e_caseOpt
    (sokPre_bhE2EGuardE MP H hcap8ℓ hcapFit hqSt hnP hnB hnO hnS hσ hsid)
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))

private theorem sokPre_initFixedSpkBobE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {idsE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {keysE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          CryptoVerification.E2E.Costed.BV256))}
    (hids : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) idsE)) ((2, 256), (2, 256)))
    (hkeys : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) keysE))
      ((1, 256), (((1, 256), (1, 256)), (1, 256)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (initFixedSpkBobE idsE keysE)))
      (2 ^ 20 + (4 * u + 4), 2 ^ 25) := by
  have hnIO18 := H.hnIO_18
  unfold initFixedSpkBobE
  dsimp only [eLet, v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hids hkeys) ?_
  refine sokPre_e2e_letE (Sa := ((2, 256), (1, 256)))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)) ?_
  refine sokPre_e2e_letE (Sa := wireTightBaseShp ℓ (2 ^ 17) (.bytes 32))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)) ?_
  exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

private theorem sokPre_initFixedSpkAliceE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {idsE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {keysE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))}
    (hids : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) idsE)) ((2, 256), (2, 256)))
    (hkeys : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) keysE))
      ((1, 256), (((1, 256), (1, 256)), ((1, 256), (1, 256))))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (initFixedSpkAliceE idsE keysE)))
      (2 ^ 20 + (4 * u + 4), 2 ^ 25) := by
  have hnIO18 := H.hnIO_18
  unfold initFixedSpkAliceE
  dsimp only [eLet, eCaseOpt, v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hids hkeys) ?_
  refine sokPre_e2e_letE
    (Sa := ((2, 256), (((2, 256), (1, 256)), wireTightBaseShp ℓ (2 ^ 17) (.bytes 32))))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)) ?_
  refine sokPre_e2e_caseOpt (Sa := ((1, 256), (1, 256)))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))

private theorem sokPre_initFixedSpkGsE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {idsE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {argE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool))}
    (hids : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) idsE)) ((2, 256), (2, 256)))
    (harg : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) argE))
      ((1, 256), ((((1, 256), (1, 256)), ((1, 256), (1, 256))), ()))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (initFixedSpkGsE idsE argE)))
      (gsStepShp ℓ u Pt) := by
  unfold initFixedSpkGsE
  dsimp only [eLet, v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hids harg) ?_
  refine sokPre_e2e_pair
    (sokPre_e2e_pair
      (sokPre_initFixedSpkAliceE MP H hcap8ℓ hcapFit
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _)))
      (sokPre_initFixedSpkBobE MP H hcap8ℓ hcapFit
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac))

set_option maxHeartbeats 1600000 in
private theorem sokPre_finishStartSlotE
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {u : ℕ}
    {gHitE : E2EExprS ℓ MP Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.hdrT
          (.prod CryptoVerification.E2E.Costed.bundleT
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
              (CryptoVerification.E2E.Costed.FinT S.N_recv)))))}
    {argsE : E2EExprS ℓ MP Γ
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.BV256 (.opt .bool))))}
    (hgh : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) gHitE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
       (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
        (wireTightShp ℓ (2 ^ 32) 0 (9 * sessionIOBound ℓ qep n + 2 ^ 17)
           (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.bundleT),
         ((32, 66), (32, 66))))))
    (hargs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) argsE))
      (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt, ((1, 256), ())))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt)
        (finishStartSlotE gHitE argsE)))
      (show Shp (.opt (liftTy (Pt := Pt) (.prod
          (e2eModelInstTy S ℓ)
          (e2eInstMetaTy S ℓ))))
        from (instElStepShp S ℓ u Pt,
              wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
                (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))) := by
  have hnIO18 := H.hnIO_18
  unfold finishStartSlotE
  dsimp only [eLet, eCaseOpt, v, Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hgh hargs) ?_
  refine sokPre_e2e_caseOpt (Sa := (((1, 256), (1, 256)), (1, 256)))
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold extractDrKey32E; e2e_lin_tac)
      (by unfold extractDrKey32E; e2e_shp_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)) ?_
  refine sokPre_e2e_caseOpt (Sa := (1, 256))
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by unfold extractSpkSk32E; e2e_lin_tac)
      (by unfold extractSpkSk32E; e2e_shp_tac))
    (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)) ?_
  refine sokPre_e2e_letE
    (Sa := (((2, 256), (2, 256)), ((1, 256), (((1, 256), (1, 256)), ((1, 256), (1, 256))))))
    (sokPre_e2e_pair
      (sokPre_e2e_pair
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold hdrIkA; e2e_lin_tac)
          (by unfold hdrIkA; e2e_shp_tac))
        (H.sokPre_e2e MP hcap8ℓ hcapFit
          (by unfold bndIkB; e2e_lin_tac)
          (by unfold bndIkB; e2e_shp_tac)))
      (sokPre_e2e_pair (by e2e_proj_tac)
        (sokPre_e2e_pair (by e2e_proj_tac)
          (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac))))) ?_
  refine sokPre_e2e_some (sokPre_e2e_pair ?_ ?_)
  · refine sokPre_e2e_pair (by e2e_proj_tac)
      (sokPre_e2e_pair (by e2e_proj_tac)
        (sokPre_e2e_pair (by e2e_proj_tac)
          (sokPre_e2e_pair (by e2e_proj_tac)
            (sokPre_e2e_pair (by e2e_proj_tac)
              (sokPre_e2e_caseOpt
                (by e2e_proj_tac)
                (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ (gsStepShp ℓ u Pt)))
                (sokPre_e2e_some (sokPre_initFixedSpkGsE MP H hcap8ℓ hcapFit
                  (by e2e_proj_tac)
                  (by e2e_proj_tac))))))))
  · exact H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)

private theorem sokPre_finishStartSpkC
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {qSt nPrins nBundles nOpks nSends u : ℕ}
    {bModeE : E2EExprS ℓ MP Γ (.opt .bool)}
    {σE : E2EExprS ℓ MP Γ
      (e2eDrvStateTy S ℓ)}
    {sidE : E2EExprS ℓ MP Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    {kr1E kr2E : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.keyIndRT}
    {acE : E2EExprS ℓ MP Γ
      CryptoVerification.E2E.Costed.BV256}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hbm : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bModeE)) ())
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sidE))
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))))
    (hkr1 : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kr1E)) (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt))
    (hkr2 : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) kr2E)) (kiRespShp ℓ (sessionIOBound ℓ qep n) Pt))
    (hac : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) acE)) (1, 256)) :
    SOKPre w ℓ capS MP H.hw0 ε
      (liftSessionComp (Pt := Pt)
        (finishStartSpkC
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
          qSt nPrins nBundles nOpks nSends bModeE σE sidE kr1E kr2E acE))
      (prefixPauseShp qStart, drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)) := by
  have hK1 : Fits w (qSt + 1) := H.fits_linear (by omega)
  have h1 : Fits w 1 := H.fits_const (by decide)
  have hKL : min (qSt + 1) (min (qStart + 1) u + 1) ≤ min (qStart + 1) (u + 1) := by omega
  have hDrvMono := drvStepShp_mono S ℓ qStart (sessionIOBound ℓ qep n) Pt (Nat.le_succ u)
  unfold finishStartSpkC
    finishStartSpkGenE
  dsimp only [liftSessionComp, eLet, eCaseOpt, v, Ext.wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair (sokPre_e2e_pair hbm hσ)
      (sokPre_e2e_pair hsid (sokPre_e2e_pair hkr1 (sokPre_e2e_pair hkr2 hac)))) ?_
  refine sokPre_e2e_caseOpt
    (sokPre_bhE2EGuardE_aux MP H hcap8ℓ hcapFit hqSt hnP hnB hnO hnS
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (sokPre_e2e_pair
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _))
      (sokPre_mono hDrvMono (by e2e_proj_tac))) ?_
  refine sokPre_e2e_caseOpt
    (sokPre_finishStartSlotE (u := u + 1) MP H hcap8ℓ hcapFit
      (by e2e_proj_tac)
      (by e2e_proj_tac))
    (sokPre_e2e_pair
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _))
      (sokPre_mono hDrvMono (by e2e_proj_tac))) ?_
  refine sokPre_e2e_pair
    (H.sokPre_e2e MP hcap8ℓ hcapFit
      (by e2e_lin_tac)
      (by dsimp only [prefixPauseShp]; e2e_shp_tac))
    ?_
  unfold drvSetInstsAndMetaE
  dsimp only [eLet, v, Ext.wk]
  refine sokPre_e2e_letE
    (sokPre_e2e_pair
      (sokPre_mono hDrvMono (by e2e_proj_tac))
      (sokPre_e2e_pair
        (sokPre_listSnocE (L := min (qStart + 1) u) (L' := min (qStart + 1) (u + 1))
          (Sel := instElStepShp S ℓ (u + 1) Pt) hK1 h1 hKL
          (by e2e_proj_tac)
          (by e2e_proj_tac))
        (sokPre_listSnocE (L := min (qStart + 1) u) (L' := min (qStart + 1) (u + 1))
          (Sel := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
          hK1 h1 hKL
          (by e2e_proj_tac)
          (by e2e_proj_tac)))) ?_
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed]
  e2e_proj_tac

set_option maxHeartbeats 1600000 in
theorem sokPre_localStartHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ} (bm : Bool)
    {σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)))}
    {sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hb' : b'.q_total ≤ b.q_total)
    (hσH : SOKPre w ℓ capS MP H.hw0 ε (.ret σHE)
      (prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hsid : SOKPre w ℓ capS MP H.hw0 ε (.ret sidE)
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC b' qStart bm σHE sidE)
      (prefixPauseShp qStart, prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)) := by
  have hnInstLe : min qStart (min b'.q_total S.N_send_tot) ≤ qStart := Nat.min_le_left _ _
  have hnSpkLe : min b'.q_total S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hb'
  have hnInst1 : Fits w (min qStart (min b'.q_total S.N_send_tot) + 1) :=
    H.fits_linear (by omega)
  have hKL : min (min qStart (min b'.q_total S.N_send_tot) + 1) (min (qStart + 1) u + 1) ≤
      min (qStart + 1) (u + 1) := by omega
  have hDrvMono := drvStepShp_mono S ℓ qStart (sessionIOBound ℓ qep n) Pt (Nat.le_succ u)
  have hSessLMono : Shp.Le (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))
      (min (qStart + 1) u, sessHStepShp ℓ u Pt)
      (min (qStart + 1) (u + 1), sessHStepShp ℓ (u + 1) Pt) :=
    ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
  have hnIO18 := H.hnIO_18
  unfold Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartBodyClampedC
  refine sokPre_bind (sokPre_ret_pair hσH hsid) ?_
  refine sokPre_bind
    (U₁ := ((prefixPauseShp qStart, drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)), (1, 256)))
    ?_ ?_
  · refine sokPre_lift1Comp
      (sokPre_ret_pair
        (sokPre_ret_fst (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
        (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))) ?_
    refine sokPre_sess_caseOpt
      (sokPre_prepStartSpkE MP H hcap8ℓ hcapFit hnInstLe hb' hnSpkLe hb' hb'
        (by e2e_proj_tac)
        (by e2e_proj_tac))
      (sokPre_e2e_pair
        (sokPre_e2e_pair
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _))
          (sokPre_mono hDrvMono (by e2e_proj_tac)))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _))) ?_
    refine sokPre_sess_bind
      (sokPre_pqxdhTestStepC MP H hcap8ℓ hcapFit hb'
        (by e2e_proj_tac)
        (by e2e_proj_tac)) ?_
    refine Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase.sokPre_sess_ite
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold Computational.Proofs.E2E.Dsl.M3Interfaces.krIsDrKeyRespE; e2e_lin_tac)
        trivial)
      ?_
      (sokPre_e2e_pair
        (sokPre_e2e_pair
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (Nat.zero_le _))
          (sokPre_mono hDrvMono
            (sokPre_drvSetStE MP H hcap8ℓ hcapFit
              (by e2e_proj_tac)
              (by e2e_proj_tac))))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial (shp_zero_le _ _)))
    refine sokPre_sess_bind
      (sokPre_pqxdhRevealSpkStepC MP H hcap8ℓ hcapFit hb'
        (by e2e_proj_tac)
        (by e2e_proj_tac)
        (by e2e_proj_tac)) ?_
    refine sokPre_sess_bind (Sa := (1, 256))
      (by
        unfold sampleBv256C
        exact sokPre_sample_e2e_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
          (.base .bv256) .unit trivial trivial (le_refl _ _)) ?_
    refine sokPre_sess_bind
      (sokPre_finishStartSpkC MP H hcap8ℓ hcapFit hnInstLe hb' hnSpkLe hb' hb'
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (sokPre_drvSetStE MP H hcap8ℓ hcapFit
          (by e2e_proj_tac)
          (by e2e_proj_tac))
        (by e2e_proj_tac)
        (by e2e_proj_tac)
        (by e2e_proj_tac)
        (by e2e_proj_tac)) ?_
    exact sokPre_e2e_pair
      (by e2e_proj_tac)
      (H.sokPre_e2e MP hcap8ℓ hcapFit
        (by unfold extractDrKey32E; e2e_lin_tac)
        (by unfold extractDrKey32E; e2e_shp_tac))
  · exact sokPre_ret_pair
      (sokPre_ret_fst (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
      (sokPre_ret_pair
        (sokPre_ret_snd (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
        (sokPre_ret_caseOpt
          (sokPre_ret_fst (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
          (sokPre_mono hSessLMono
            (sokPre_ret_snd (sokPre_ret_fst (sokPre_var MP H.hw0 _ (.succ .zero)))))
          (sokPre_ret_caseOpt
            (sokPre_ret_snd (sokPre_var MP H.hw0 _ (.succ .zero)))
            (sokPre_mono hSessLMono
              (sokPre_ret_snd (sokPre_ret_fst (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))))
            (sokPre_snocAtomicE MP H hnInst1 hKL
              (sokPre_mono (U₁ := (min (qStart + 1) u, sessHStepShp ℓ u Pt))
                ⟨le_rfl, sessHStepShp_mono (Nat.le_succ u)⟩
                (sokPre_ret_snd (sokPre_ret_fst (sokPre_var MP H.hw0 _ (.succ (.succ (.succ .zero)))))))
              (sokPre_initKemFailSessionTrackE2EE MP H hcap8ℓ hcapFit
                (sokPre_var MP H.hw0 _ .zero))))))

end SOKHeadroom

end SubCPart

section ClosePart

open scoped BigOperators
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (BV256 e2eOps e2eSig keyIndRT)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (Comp Env Expr TwoStageCostedReduction Ty Var atomicE2EOps atomicPureOps
  atomicSig e2eSessionTargetIface keyIndQT prefixCtxT sidT smQT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  localStartHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftSessionComp)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetStE)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy renComp
  renExpr wk1Comp)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (mem_gsupp_bind_of mem_gsupp_pure_self)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_bindE compFitsW_caseSumE
  compFitsW_iteE compFitsW_retE)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (encode_nat_length
  natToBits_length_le_iff prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody (FinishSpkBodyPostShp
  finishStartSpkGen_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps stepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_exprFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit (PrefixInitEqFor
  PrefixInitInvOKFor PrefixResumeEqFor PrefixResumeInvExOKFor PrefixResumeInvOKFor
  guarded_init_gsupp_eq_empty guarded_init_reach1_with_inv guarded_resume_gsupp_eq_flip
  guarded_resume_reach2_and_ansPost_with_inv guarded_resume_reach2_and_ansPost_with_inv_ex)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (GuardedPostOnlySemFor
  GuardedPreOnlySemFor PrefixReach1Inv PrefixReach2Inv PrefixReachPInv PrefixReachPInvEx)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (prefixKiStepHaltedC_prefixSem_anyA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv chDone_closed_reach1_to_reach2 drvFlipPres_canonicalInv
  emptyPrefixState_canonicalInv emptyPrefixState_canonicalPreInv guardedPostOnlySem_closed
  guardedPreOnlySem_closed)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed (qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (EnvSatG
  PrefixLiftActiveTag SOKPre SatG compFitsW_anti_on_queriesIn compFitsW_compUnInl compFitsW_inlR
  ghostSnapWFW_sat_2pow20 gsupp_inlR gsupp_mono_on_queriesIn queriesIn_prefixLiftActiveTag_inlR
  sokPre_bind sokPre_caseSum_any sokPre_ite_any sokPre_mono sokPre_of_qFree_ret sokPre_ret_pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr (GsTight
  four_qTot_add_five_le_144 gsShpK_le gsTight_mono haltedStepLocalSmGenC_prefixReachShp_tight
  haltedStepLocalSmGenC_prefix_compFitsW_tight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  drvStepShp drvStepShp_mono finFits32Lay_keyIndQLayA finFits32Lay_sidLayA prefixHeadroom_of_hyps
  prefixStepShp satG_smQenc_of_encode_le satG_wireTightShp_of_layEnc_le sessHStepShp
  sessHStepShp_mono sokPre_ret_fst sokPre_ret_inl sokPre_ret_inr sokPre_ret_snd
  valFitsW_prefixStepShp valFitsW_qenc_of_qIn wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (sokPre_defaultPrefixCtxHaltedE
  sokPre_drvSetBitHaltedE sokPre_emptyDrvStateHaltedE sokPre_var)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubA2 (sokPre_extSmStepHaltedC
  sokPre_finishPrefixHaltedClampedC sokPre_promoteSlotKHaltedC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDSubB2 (prefixRespShp
  sokPre_kiStepHaltedClampedC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_compUnInl2_inlR gsupp_liftPureRed2_handlePre lowerPrefixOpC lowerPrefixOpC_bind
  lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixPauseShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PausedT PrefixReach1
  PrefixReach2 PrefixReachP PrefixStateSem prefixReach1_iff prefixReach2_iff prefixReachP_iff
  prefixReachShp prefixReachShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (pesupp_of_qFree pesupp_pair
  MPrimGuardOn extSmStepHaltedC_drvPost two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (mem_gsupp_caseOpt_none
  mem_gsupp_caseOpt_some mem_gsupp_of_comp_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem (pSuppNF_renComp_liftRet_of_kESuppNF
  promoteSlotKC_clamped_prefixSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

abbrev hwPos {w : ℕ} (hWin : RAMWordWindow w) : 0 < w :=
  lt_of_lt_of_le (by decide : 0 < 64) hWin.1

private abbrev KO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev rawPrefixRed {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k

private def prefixSubsClamped {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qStart nInst : ℕ) :=
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w =>
      subs0.promoteSlotKC_queries nInst kE idxOptE σE w }

/-! ## §1. Answer-Predicate Bridges, `lowerPrefixOpC` Lowering, & Query-Shape Helpers -/

section Bridges

/-- Any answer predicate bounded on `PrefixLiftActiveTag` by `prefixLiftAnsPred` satisfies
`MPrimGuardOn`. -/
theorem mprimGuardOn_of_le_prefixLiftAnsPred {ℓ w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS g x y) :
    MPrimGuardOn A :=
  fun o ho x y hAx => hA (.inl (.inl ⟨o, ho⟩)) trivial x y hAx

/-- Direct `SOKPre` → `lowerPrefixOpC` bridge under any `A ≤ prefixLiftAnsPred` on
`PrefixLiftActiveTag`. -/
private theorem sokPre_lowerPrefixOpC_ans {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS g x y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ}
    {c₀ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {U : Shp t}
    (hc : SOKPre w ℓ capS MP hw0 ε c₀ U)
    {ρ : Env Γ} (hF : EnvFitsW w (aEnc ℓ Pt) ρ) (hS : EnvSatG ℓ Pt ε ρ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ ∧
      ∀ y ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ),
        SatG ℓ Pt t U y := by
  obtain ⟨hf₀, hs₀⟩ := hc ρ hF hS
  have hQ := queriesIn_prefixLiftActiveTag_inlR MP w hw0 c₀
  have hEnc : (@sEnc (atomicSig ℓ Pt) _) = aEnc ℓ Pt := rfl
  have hf1 : compFitsW w (@sEnc (atomicSig ℓ Pt) _) A
      (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
        (lowerPrefixOpC ℓ Pt MP w hw0 c₀)) ρ :=
    compFitsW_anti_on_queriesIn w (@sEnc (atomicSig ℓ Pt) _) hA _ hQ ρ
      ((compFitsW_inlR _ _ w (aEnc ℓ Pt) _ _ ρ).2 hf₀)
  refine ⟨(compFitsW_inlR _ _ w (@sEnc (atomicSig ℓ Pt) _) A _ ρ).1 hf1, fun y hy => ?_⟩
  have hEqA : gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
        (lowerPrefixOpC ℓ Pt MP w hw0 c₀)) ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ) :=
    gsupp_inlR _ (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ)) A
      (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ
  have hy1 : y ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
        (lowerPrefixOpC ℓ Pt MP w hw0 c₀)) ρ) :=
    hEqA.symm ▸ hy
  have hy2 := gsupp_mono_on_queriesIn hA _ hQ ρ y hy1
  have hEqL : gsupp (prefixLiftIface ℓ Pt MP w hw0)
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS)
      (wireEval (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
        (lowerPrefixOpC ℓ Pt MP w hw0 c₀)) ρ) =
      gsupp (HaltedPrefixReachSOKDBase.I_lift ℓ Pt MP w hw0)
        (HaltedPrefixReachSOKDBase.A_lift ℓ Pt MP w hw0 capS)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ) :=
    gsupp_inlR _ (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (SessG ℓ))
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS)
      (lowerPrefixOpC ℓ Pt MP w hw0 c₀) ρ
  exact hs₀ y (hEqL ▸ hy2)

private theorem compFitsW_compUnInl2_inlR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP)
      (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
        (modelRawTbl ℓ Pt W MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)) Γ t)
    {h1 h2} (ρ : Env Γ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A
        (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl
          (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl
            (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _
              (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt W) c) h1) h2) ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) c ρ := by
  rw [compFitsW_compUnInl, compFitsW_compUnInl, compFitsW_inlR]; rfl

private theorem compFitsW_liftPureRed2_init_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [rIn]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).init ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.init) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem compFitsW_liftPureRed2_chDone_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, aOut]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).chDone ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.chDone) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem compFitsW_liftPureRed2_resume_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, R.π, rIn2]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).resume ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.resume) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem compFitsW_liftPureRed2_finish_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, aOut, rIn2]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).finish ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.finish) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem compFitsW_liftPureRed2_handlePre_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, Cd.Q]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).handlePre ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.handlePre) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem compFitsW_liftPureRed2_handlePost_iff {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, Cd.Q]) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).handlePost ρ ↔
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.handlePost) ρ :=
  compFitsW_compUnInl2_inlR MP A _ ρ

private theorem gsupp_liftPureRed2_handlePost {ℓ : ℕ} {Pt : Type}
    {ιW κ : Type} {W : OracleSpec ιW}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out)
    (A : AnsPred (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I))
    (ρ : Env [R.σ, Cd.Q]) :
    gsupp (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I) A
        (wireEval (liftPureRed2 MP R).handlePost ρ) =
      gsupp (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I)) (AnsPred.inl A)
        (wireEval (Computational.Proofs.ReductionDsl.OpQuery.liftC I
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt W)
          (modelRawTbl ℓ Pt W MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I) R.handlePost) ρ) :=
  gsupp_compUnInl2_inlR MP A R.handlePost ρ

/-- `SatG` on `keyIndQenc kq` at `wireTightShp ℓ (2 ^ 32) 0 nIO (keyIndQT S)`. -/
private theorem satG_keyIndQenc_of_qIn {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} (hS : SetupFits32 S)
    {kq : (keyIndSpec S).Domain}
    (ht : (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    SatG ℓ Pt (keyIndQT (ℓ := ℓ) (Pt := Pt) S)
      (wireTightShp ℓ (2 ^ 32) 0 nIO (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))
      (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) := by
  have hklen : (BitCodec.encode kq).length ≤ nIO := by
    change (false :: false :: BitCodec.encode kq).length ≤ nIO at ht
    simpa using le_trans (Nat.le_succ _) (Nat.le_of_succ_le ht)
  rw [← CompGameDesSer.keyIndQLayA_layEnc (ℓ := ℓ) (Pt := Pt) S kq] at hklen
  exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_keyIndQLayA hS) hklen

/-- `SatG` on `sidV sid` at `wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (sidT S)`. -/
private theorem satG_sidV_of_setupFits32 {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} (hS : SetupFits32 S)
    (sid : SignalPqxdh.SessionId S) :
    SatG ℓ Pt (sidT (ℓ := ℓ) (Pt := Pt) S)
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
      (_root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid) := by
  have hlen : (BitCodec.encode sid).length ≤ 2 ^ 17 := by
    have hNat : ∀ k : ℕ, k < 2 ^ 32 → (BitCodec.encode k).length ≤ 66 := by
      intro k hk
      rw [encode_nat_length]
      have hlen32 := (natToBits_length_le_iff 32 k).2 hk
      omega
    have hfin : ∀ {N : ℕ} (x : Fin N), N ≤ 2 ^ 32 → (BitCodec.encode x).length ≤ 66 :=
      fun x hN => hNat x.val (lt_of_lt_of_le x.isLt hN)
    rcases sid with ⟨u, j⟩ | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, j, l⟩
    · have h0 := hNat 0 (by decide); have h1 := hfin u hS.1; have h2 := hfin j hS.2.2.2.2.1
      change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
    · have h0 := hNat 1 (by decide); have h1 := hfin u hS.1; have h2 := hfin j hS.2.2.2.2.2
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
    · have h0 := hNat 2 (by decide); have h1 := hfin u hS.1; have h2 := hfin j hS.2.1; have h3 := hfin o hS.2.2.1
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++ BitCodec.encode o).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
    · have h0 := hNat 3 (by decide); have h1 := hfin u hS.1; have h2 := hfin j hS.2.1; have h3 := hfin l hS.2.2.2.1
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++ BitCodec.encode l).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
  rw [← CompGameDesSer.sidLayA_layEnc (ℓ := ℓ) (Pt := Pt) S sid] at hlen
  exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_sidLayA hS) hlen

/-- `SatG` on `smQenc sq` at `wireTightShp ℓ (2 ^ 32) 0 nIO smQT`. -/
private theorem satG_smQenc_of_qIn {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {i : ℕ} {sq : (SessG ℓ).Domain}
    (ht : (BitCodec.encode (Sum.inr ⟨i, sq⟩ : (BhG S ℓ).Domain)).length ≤ nIO) :
    SatG ℓ Pt (smQT (ℓ := ℓ) (Pt := Pt))
      (wireTightShp ℓ (2 ^ 32) 0 nIO (smQT (ℓ := ℓ) (Pt := Pt)))
      (_root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq) := by
  have hsqlen : (BitCodec.encode sq).length ≤ nIO := by
    change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length ≤ nIO at ht
    simp only [List.length_cons, List.length_append] at ht
    omega
  exact satG_smQenc_of_encode_le hsqlen

/-- `SOKPre` wrapper for `prefixKiStepHaltedC` over `prefixSubsClamped`. -/
private theorem sokPre_prefixKiStepHaltedC {S : Setup} {ℓ qep w n capS : ℕ}
    {b b' : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {nInst : ℕ}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt)}
    {kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)}
    (hb' : b'.q_total ≤ b.q_total)
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hσH : SOKPre w ℓ capS MP H.hw0 ε (.ret σHE)
      (prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hkq : SOKPre w ℓ capS MP H.hw0 ε (.ret kqE)
      (wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n)
        (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (prefixKiStepHaltedC (prefixSubsClamped S ℓ MP qStart nInst) b' σHE kqE)
      (prefixRespShp w ℓ qStart (sessionIOBound ℓ qep n) capS S Pt,
       prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) (u + 1)) := by
  unfold prefixKiStepHaltedC
  dsimp only [prefixSubsClamped, prefixSubprogramsHalted, Expr.v0, Expr.v1]
  refine sokPre_bind (sokPre_ret_pair hσH hkq) ?_
  refine sokPre_bind
    (sokPre_kiStepHaltedClampedC MP H hcap8ℓ hcapFit hb' hu
      (sokPre_ret_fst (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
      (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))) ?_
  exact sokPre_ret_pair
    (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
    (sokPre_ret_pair
      (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))
      (sokPre_mono
        (U₁ := (min (qStart + 1) u, sessHStepShp ℓ u Pt))
        ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
        (sokPre_ret_snd (sokPre_ret_fst (sokPre_var MP H.hw0 _ (.succ .zero))))))

/-- `SOKPre` wrapper for `(prefixSubprogramsHalted ...).promoteSlotKC nInst`. -/
private theorem sokPre_promoteSlotKC_clamped {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {qSt u Sk : ℕ}
    {kE : Expr (KO ℓ MP) Γ .nat}
    {idxOptE : Expr (KO ℓ MP) Γ (.opt .nat)}
    {σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt)}
    (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart)
    (hk : SOKPre w ℓ capS MP H.hw0 ε (.ret kE) Sk)
    (hidx : SOKPre w ℓ capS MP H.hw0 ε (.ret idxOptE) (prefixPauseShp qStart))
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u)) :
    let drvS := drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u
    let ctxS : Shp (prefixCtxT (ℓ := ℓ) (Pt := Pt)) := ((2, 256), ((2, 256), (1, 256)))
    SOKPre w ℓ capS MP H.hw0 ε
      ((prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart).promoteSlotKC
        qSt kE idxOptE σE)
      ((prefixPauseShp qStart, drvS), (ctxS, (prefixPauseShp qStart, drvS))) := by
  intro drvS ctxS
  dsimp only [prefixSubprogramsHalted, Expr.v0]
  have hFitQ : Fits w qSt := H.fits_linear (by omega)
  refine sokPre_bind (sokPre_ret_pair hk (sokPre_ret_pair hidx hσ)) ?_
  refine sokPre_ite_any ?_ ?_ ?_
  · exact sokPre_of_qFree_ret (by simp only [qFree, Bool.and_self])
      fun _ _ _ => ⟨by simp only [exprFitsW]; exact ⟨trivial, hFitQ⟩, trivial⟩
  · exact sokPre_promoteSlotKHaltedC MP H hcap8ℓ hcapFit hqSt hSk
      (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
      (sokPre_ret_fst (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
      (sokPre_ret_snd (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
  · exact sokPre_ret_inl
      (sokPre_ret_pair
        (sokPre_ret_fst (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
        (sokPre_ret_snd (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))))

end Bridges

/-! ## §2. `GsTight` Preservation Across All Non-DR Steps -/

section GsTightPreservation

/-- Any newly allocated `gs` from `FinishSpkBodyPostShp` (at `epMax = 0`) satisfies
`gsShpK ℓ Pt 0` (hence `gsShpK ℓ Pt (2 * u')` for every `u'`). -/
private theorem sat_gsShpK0_of_initGs {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (gsAtomicTy ℓ Pt).denote}
    (hg1 : Computational.Proofs.WordRAM.Session.SpkSessOKLib.GhostSnapWFW 0 gs.1.1)
    (hg2 : Computational.Proofs.WordRAM.Session.SpkSessOKLib.GhostSnapWFW 0 gs.1.2)
    (htail : gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], [])))))))))) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp.gsShpK ℓ Pt 0) gs := by
  have hSat1 : Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20, 2 ^ 25) gs.1.1 :=
    ghostSnapWFW_sat_2pow20 (by decide) hg1
  have hSat2 : Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20, 2 ^ 25) gs.1.2 :=
    ghostSnapWFW_sat_2pow20 (by decide) hg2
  have h1 : Sat (aEnc ℓ Pt) (.base .ghostSt) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) gs.1.1 :=
    ⟨hSat1.1.trans (by dsimp only; omega), hSat1.2.trans (by dsimp only; omega)⟩
  have h2 : Sat (aEnc ℓ Pt) (.base .ghostSt) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) gs.1.2 :=
    ⟨hSat2.1.trans (by dsimp only; omega), hSat2.2.trans (by dsimp only; omega)⟩
  rcases gs with ⟨⟨gA, gB⟩, b2, tail⟩
  dsimp only at htail
  subst htail
  exact ⟨⟨h1, h2⟩, trivial, trivial,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩, trivial,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

private abbrev psupp_of_qFree := @pesupp_of_qFree

private theorem psupp_caseOpt_triv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : PSuppNF ℓ Pt MP w hw0 A P n R)
    (hs : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseOpt e n s) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
  · intro ρ hP y hy
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_caseOpt_of_qFree ℓ Pt MP w hw0 e n s hq) hy
    dsimp only [wireEval] at hy'
    rcases hEv : e.eval ρ with _ | x
    · rw [hEv] at hy'; exact hn ρ hP y hy'
    · rw [hEv] at hy'; exact hs (.cons x ρ) hP y hy'
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = false := Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 n).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 s).renameM
              (_root_.ReductionDsl.liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.ReductionDsl.OpQuery.liftC]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    rcases optVal with _ | x
    · exact hn ρ hP y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) hP y (mem_gsupp_caseOpt_some hy1)

private theorem psupp_ite_triv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (c : Expr (KO ℓ MP) Γ .bool)
    {a b : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) c = true)
    (ha : PSuppNF ℓ Pt MP w hw0 A P a R)
    (hb : PSuppNF ℓ Pt MP w hw0 A P b R) :
    PSuppNF ℓ Pt MP w hw0 A P (.ite c a b) R := by
  intro ρ hP y hy
  have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 c a b hq) hy
  dsimp only [wireEval] at hy'
  cases hEv : c.eval ρ
  · rw [hEv] at hy'; exact hb ρ hP y hy'
  · rw [hEv] at hy'; exact ha ρ hP y hy'

/-- **`localStartHaltedClampedC` preserves `GsTight`** (`GsTight S ℓ u → GsTight S ℓ u'` for any
`u ≤ u'`). -/
private theorem localStartHaltedClampedC_gsTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b_on : QueryBudget) (qStart : ℕ) (bm : Bool) {u u' : ℕ} (hu : u ≤ u')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfSid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    {P : Env Γ → Prop}
    (hTight : ∀ ρ, P ρ → GsTight S ℓ u (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (localStartHaltedClampedC b_on qStart bm σHE sidE)
      (fun _ y => GsTight S ℓ u' y.2) := by
  let hw0 := hwPos hWin
  let nInst_on := min qStart (min b_on.q_total S.N_send_tot)
  let nSpk_on := min b_on.q_total S.N_spk_tot
  let InstPost : (drvTy S ℓ Pt).denote → (drvTy S ℓ Pt).denote → Prop := fun d0 d' =>
    ∀ inst ∈ d'.2.2.2.1, inst ∈ d0.2.2.2.1 ∨
      ∀ gs ∈ inst.2.2.2.2.2,
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
          (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp.gsShpK ℓ Pt 0) gs
  have hbind : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {a b0 : Ty (atomicSig ℓ Pt)}
      {P' : Env Γ' → Prop} {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ' a}
      {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ') b0}
      {Ra : Env Γ' → a.denote → Prop} {R' : Env Γ' → b0.denote → Prop},
      PSuppNF ℓ Pt MP w hw0 A P' c Ra →
      PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P' (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
        (fun ρ' y => R' (envTl ρ') y) →
      PSuppNF ℓ Pt MP w hw0 A P' (.bind c k) R' := fun hc hk => CSuppNF.bind hc hk
  have hqfPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE sidE) = true := by
    simp only [qFree, hqfS, hqfSid, Bool.and_self]
  let τp0 : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let τout : Ty (atomicSig ℓ Pt) :=
    liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt BV256))
  unfold localStartHaltedClampedC
  refine hbind (a := τp0) (Ra := fun ρ p0 => p0.1 = σHE.eval ρ)
    (psupp_of_qFree hqfPair fun _ _ => rfl) ?_
  refine hbind (Γ' := τp0 :: Γ) (a := τout)
    (Ra := fun ρ1 rBody => InstPost (envHd ρ1).1.1 rBody.1.2) ?_ ?_
  · have lsc_caseOpt : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
        (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' (.opt a))
        (n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' t)
        (s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ') t),
        liftSessionComp (Pt := Pt) (.caseOpt e n s) =
          .caseOpt (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e)
            (liftSessionComp (Pt := Pt) n) (liftSessionComp (Pt := Pt) s) := fun _ _ _ => rfl
    have lsc_bind : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b0 : Ty (e2eSig ℓ)}
        (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' a)
        (k : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ') b0),
        liftSessionComp (Pt := Pt) (.bind c k) =
          .bind (liftSessionComp (Pt := Pt) c) (liftSessionComp (Pt := Pt) k) := fun _ _ => rfl
    have lsc_ret : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
        (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t),
        liftSessionComp (Pt := Pt)
            (Comp.ret (I := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) e) =
          .ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) :=
      fun _ => rfl
    have lsc_ite : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
        (c : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' .bool)
        (a b : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' t),
        liftSessionComp (Pt := Pt) (.ite c a b) =
          .ite (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) c)
            (liftSessionComp (Pt := Pt) a) (liftSessionComp (Pt := Pt) b) := fun _ _ _ => rfl
    have rc_caseOpt : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
        (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr (KO ℓ MP) Γ₁ (.opt a))
        (n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ t)
        (s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ₁) t),
        renComp f (.caseOpt e n s) =
          .caseOpt (renExpr f e) (renComp f n)
            (renComp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f) s) :=
      fun _ _ _ _ => rfl
    have rc_bind : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {a b0 : Ty (atomicSig ℓ Pt)}
        (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
        (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ a)
        (k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ₁) b0),
        renComp f (.bind c k) =
          .bind (renComp f c)
            (renComp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f) k) :=
      fun _ _ _ => rfl
    have rc_ret : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
        (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr (KO ℓ MP) Γ₁ t),
        renComp (I0 := e2eSessionTargetIface ℓ Pt) f (.ret e) = .ret (renExpr f e) :=
      fun _ _ => rfl
    have rc_ite : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
        (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Expr (KO ℓ MP) Γ₁ .bool)
        (a b : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ t),
        renComp f (.ite c a b) = .ite (renExpr f c) (renComp f a) (renComp f b) :=
      fun _ _ _ _ => rfl
    unfold lift1Comp wk1Comp Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartBodyClampedC
    refine hbind (Γ' := τp0 :: Γ)
      (a := liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)))
      (Ra := fun ρ1 argVal => argVal.1 = (envHd ρ1).1.1)
      (psupp_of_qFree rfl fun ρ1 _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl) ?_
    rw [lsc_caseOpt, rc_caseOpt]
    refine psupp_caseOpt_triv _ ?_ ?_
    · rw [lsc_ret, rc_ret]
      refine psupp_of_qFree rfl fun ρ2 h => ?_
      rcases ρ2 with _ | ⟨argVal, ρ1⟩
      have harg : argVal.1 = (envHd ρ1).1.1 := h.2
      intro inst hinst
      exact Or.inl (harg ▸ hinst)
    · rw [lsc_bind, rc_bind]
      refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
      rw [lsc_ite, rc_ite]
      refine psupp_ite_triv _ rfl ?_ ?_
      · rw [lsc_bind, rc_bind]
        refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        rw [lsc_bind, rc_bind]
        refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        rw [lsc_bind, rc_bind]
        let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)
        let τuj : Ty (e2eSig ℓ) :=
          .prod (CryptoVerification.E2E.Costed.FinT S.N_id)
            (CryptoVerification.E2E.Costed.FinT S.N_recv)
        let τr : Ty (e2eSig ℓ) :=
          .prod keyIndRT (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
        let Γ_fin0 : List (Ty (e2eSig ℓ)) := [BV256, τr, τr, τuj, τ0]
        let σMidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
            (e2eDrvStateTy S ℓ) :=
          drvSetStE (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ .zero)))
        let argsFinE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
            (.prod (CryptoVerification.E2E.Costed.sidT S) (.prod keyIndRT (.prod keyIndRT BV256))) :=
          .pair (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
            (.pair (.fst (.var (.succ (.succ .zero))))
              (.pair (.fst (.var (.succ .zero))) (.var .zero)))
        refine hbind
          (Γ' := liftCtx (Pt := Pt) Γ_fin0 ++ τp0 :: Γ)
          (a := liftTy (Pt := Pt) (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
          (Ra := fun ρ6 rFin0 =>
            InstPost (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1.1 rFin0.2)
          ?_ ?_
        · unfold finishStartSpkC
          refine pSuppNF_renComp_liftRet_of_kESuppNF S ℓ w (2 ^ 17) hw0 MP hMPrim
            (Γ₁ := Γ_fin0) (t := .prod (.opt .nat) (e2eDrvStateTy S ℓ)) _ _
            (fun _ => True)
            (fun ρs rFin0 => InstPost (ρs.get (.succ (.succ (.succ (.succ .zero))))).1 rFin0.2)
            ?_ fun ρ6 hp => ?_
          · refine KESuppNF.conseq
              (finishStartSpkGen_sem (S := S) (MP := MP) (cap := 2 ^ 17) (Γ := Γ_fin0)
                hWin (epMax := 0) (Nat.zero_le _) nInst_on b_on.q_total nSpk_on b_on.q_total
                b_on.q_total (.some (.bool bm)) σMidE argsFinE rfl)
              (fun _ _ => trivial) fun ρs rFin0 _ hShp => ?_
            have hInstMid :
                ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
                  σMidE).eval ρs).2.2.2.1 =
                  (ρs.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 := rfl
            rcases hShp with hEqD | ⟨x, _, hEqD, -, -, hx⟩
            · intro inst hinst
              rw [hEqD, hInstMid] at hinst
              exact Or.inl hinst
            · intro inst hinst
              rw [hEqD, hInstMid] at hinst
              rcases List.mem_append.1 (List.mem_of_mem_take hinst) with hOld | hNew
              · exact Or.inl hOld
              · rw [List.mem_singleton] at hNew
                subst hNew
                exact Or.inr fun gs hgs =>
                  let ⟨hg1, hg2, htail⟩ := hx gs hgs
                  sat_gsShpK0_of_initGs hg1 hg2 htail
          · rcases ρ6 with _ | ⟨ac, _ | ⟨r2, _ | ⟨r1, _ | ⟨uj', _ | ⟨argVal, ρ1⟩⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hp ⊢
            have hArg6 : argVal.1 = (envHd ρ1).1.1 := hp.1.1.1.2
            refine ⟨.cons ac (.cons r2 (.cons r1 (.cons uj' (.cons argVal .nil)))), trivial,
              fun _ v => ?_, fun rFin0 hr => ?_⟩
            · rcases v with _ | (_ | (_ | (_ | (_ | v))))
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · exact nomatch v
            · change InstPost argVal.1 rFin0.2 at hr
              rwa [hArg6] at hr
        · rw [lsc_ret, rc_ret]
          refine (pesupp_pair
            (psupp_of_qFree (R := fun ρ7 x => x = envHd ρ7) rfl
              fun ρ7 _ => by rcases ρ7 with _ | ⟨_, _⟩; rfl)
            (fun _ _ _ _ => trivial)).conseq (fun _ h => h) fun ρ7 y hp ⟨hx, _⟩ => ?_
          rcases ρ7 with _ | ⟨rFin, ρ6⟩
          simp only [envHd_cons, envTl_cons] at hp hx ⊢
          rw [hx]
          exact hp.2
      · rw [lsc_ret, rc_ret]
        refine psupp_of_qFree rfl fun ρ4 h => ?_
        rcases ρ4 with _ | ⟨r1, _ | ⟨uj', _ | ⟨argVal, ρ1⟩⟩⟩
        have harg : argVal.1 = (envHd ρ1).1.1 := h.1.2
        intro inst hinst
        exact Or.inl (harg ▸ hinst)
  · -- Outer `.ret`: only need `y.2.1 = (envHd ρ2).1.2`, independent of tracker `caseOpt`
    refine (pesupp_pair
      (fun _ _ _ _ => trivial)
      (pesupp_pair
        (psupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 d => d = (envHd ρ2).1.2) rfl
          fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
        (fun _ _ _ _ => trivial))).conseq
      (fun _ h => h) fun ρ2 y hp ⟨_, hy1, _⟩ => ?_
    rcases ρ2 with _ | ⟨rBody, _ | ⟨p0, ρ⟩⟩
    simp only [envHd_cons, envTl_cons] at hp hy1 ⊢
    obtain ⟨⟨hP, hp0⟩, hInstPost⟩ := hp
    intro inst hinst gs hgs
    rw [hy1] at hinst
    rcases hInstPost inst hinst with hOld | hNew
    · rw [hp0] at hOld
      exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega))
        (hTight ρ hP inst hOld gs hgs)
    · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (Nat.zero_le _)) (hNew gs hgs)

end GsTightPreservation

/-! ## §3. Core Per-Phase `compFitsW` & Walker-Shape Closers (`Rp` & `Rp'`) -/

section CoreClosers

/-- 6-phase `compFitsW` bundle (`init`, `handlePre`, `chDone`, `resume`, `handlePost`, `finish`)
parameterized over reachability predicates `R1`, `RP` (`∃ t`-independent), `R2`.
Matches `HaltedCompPureKit.HaltedPrefixRedCodeResidualWide.phases_sim` (conjunct 6) without
requiring `PausedT t` or `Q_in t` on `resume`. -/
@[expose] def PrefixPhasesCompFitsWFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qTot : ℕ)
    (R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cCh : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool) : Prop :=
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cInit (.cons () .nil) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → R1 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cCh (.cons s (.cons bOut .nil))) ∧
  (∀ pv s (y : Bool), RP pv s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPost
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cFin (.cons s (.cons bOut (.cons y .nil))))

/-- Concrete 6-phase `compFitsW` bundle on `Rp := haltedPurePrefixRed2Sat`. -/
@[expose] def HaltedPurePrefixRed2SatPhasesCompFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
  PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2
    Rp.init Rp.handlePre Rp.chDone Rp.resume Rp.handlePost Rp.finish

/-- Concrete 6-phase `compFitsW` bundle on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def HaltedPurePrefixRed2GuardedPhasesCompFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2
    Rp'.init Rp'.handlePre Rp'.chDone Rp'.resume Rp'.handlePost Rp'.finish

/-- Abstract `For`-style lift of 6-phase `compFitsW` across `qEncBundle32OkPureE` guarding
(opaque in `gE` and all 6 phase computations so `haltedPurePrefixRed2Sat` is never unfolded). -/
private theorem guarded_phases_compFitsW_of_sat_for {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w} {MP : ModelPrimArgs ℓ Pt}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {qTot : ℕ}
    {R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {gE : Expr (atomicPureOps ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool}
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    {cPre cPreG : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))}
    {cCh : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cPost cPostG : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cFin : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hgFits : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      (BitCodec.encode t).length ≤ nIO →
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) gE
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hPreG : cPreG = .ite gE cPre
      (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))))
    (hPostG : cPostG = .ite gE cPost
      (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hSat : PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2
      cInit cPre cCh cRes cPost cFin) :
    PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2
      cInit cPreG cCh cRes cPostG cFin := by
  subst hPreG; subst hPostG
  obtain ⟨hInit, hPre, hCh, hRes, hPost, hFin⟩ := hSat
  refine ⟨hInit, fun m t s ht hm h1 => ?_, hCh, hRes, fun m t s ht hm h2 => ?_, hFin⟩
  · exact compFitsW_iteE (hgFits s t ht) (fun _ => hPre m t s ht hm h1)
      (fun _ => compFitsW_retE ⟨trivial, trivial⟩)
  · exact compFitsW_iteE (hgFits s t ht) (fun _ => hPost m t s ht hm h2)
      (fun _ => compFitsW_retE ⟨trivial, trivial⟩)

/-- Lift 6-phase `compFitsW` from unguarded `Rp := haltedPurePrefixRed2Sat` to guarded
`Rp' := haltedPurePrefixRed2Guarded` using `compFitsW_iteE` + `qEncBundle32OkPureE_exprFitsW`. -/
private theorem guarded_phases_compFitsW_of_sat {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    {R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    (hSat : HaltedPurePrefixRed2SatPhasesCompFitsW S ℓ MP qep w (sessionIOBound ℓ qep n)
      (hwPos hWin) A b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs) k (prefixQTot b qStart qs) R1 RP R2) :
    HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w (sessionIOBound ℓ qep n)
      (hwPos hWin) A b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs) k (prefixQTot b qStart qs) R1 RP R2 := by
  dsimp only [HaltedPurePrefixRed2GuardedPhasesCompFitsW, HaltedPurePrefixRed2SatPhasesCompFitsW,
    haltedPurePrefixRed2Guarded, guardPurePrefixRed2] at hSat ⊢
  have hIO512 : 512 ≤ sessionIOBound ℓ qep n := by have := H.hnIO_18; omega
  have h16 : 16 * w * (sessionIOBound ℓ qep n + 3) < 2 ^ w :=
    H.fits_opIo (io := sessionIOBound ℓ qep n + 2) (by omega)
  exact guarded_phases_compFitsW_of_sat_for (gE := qEncBundle32OkPureE S ℓ Pt)
    (fun s t ht => qEncBundle32OkPureE_exprFitsW S hS ℓ w (sessionIOBound ℓ qep n) hWin.1 hIO512 h16 s t ht)
    rfl rfl hSat

private theorem guardPre_mem_gsupp_liftPureRed2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP)
      (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) :
    ∀ (s : R.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval (guardPurePrefixRed2 S ℓ w (liftPureRed2 MP R)).handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Computational.Proofs.ReductionDsl.OpQuery.liftC
            (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.handlePre)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧
        v = .inl (.inl (.inl (.inl ())), s)) := by
  intro s t v hv
  dsimp only [guardPurePrefixRed2] at v hv
  have hCond : (qEncBundle32OkPureE S ℓ Pt).eval
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp t) :=
    qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w s t
  change v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (if (qEncBundle32OkPureE S ℓ Pt).eval
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true then
        wireEval (liftPureRed2 MP R).handlePre
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
      else pure (.inl (.inl (.inl (.inl ())), s))) at hv
  rw [hCond] at hv
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hv
    exact Or.inl ⟨hb, gsupp_liftPureRed2_handlePre MP R A
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ▸ hv⟩
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hv
    exact Or.inr ⟨hb, mem_gsupp_pure hv⟩

private theorem guardPost_mem_gsupp_liftPureRed2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP)
      (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) :
    ∀ (s : R.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval (guardPurePrefixRed2 S ℓ w (liftPureRed2 MP R)).handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Computational.Proofs.ReductionDsl.OpQuery.liftC
            (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.handlePost)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧
        v = (.inl (.inl (.inl ())), s)) := by
  intro s t v hv
  dsimp only [guardPurePrefixRed2] at v hv
  have hCond : (qEncBundle32OkPureE S ℓ Pt).eval
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp t) :=
    qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w s t
  change v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (if (qEncBundle32OkPureE S ℓ Pt).eval
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) = true then
        wireEval (liftPureRed2 MP R).handlePost
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
      else pure (.inl (.inl (.inl ())), s)) at hv
  rw [hCond] at hv
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hv
    exact Or.inl ⟨hb, gsupp_liftPureRed2_handlePost MP R A
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ▸ hv⟩
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hv
    exact Or.inr ⟨hb, mem_gsupp_pure hv⟩

private theorem liftPureRed2_phases_of_lower {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP)
      (Computational.Proofs.WordRAM.Form1.Composition.Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qTot : ℕ)
    (R1 : ℕ → R.σ.denote → Prop) (RP : R.π.denote → R.σ.denote → Prop)
    (R2 : ℕ → R.σ.denote → Prop) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.init) (.cons () .nil) →
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.handlePre)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    (∀ m s (bOut : Bool), m ≤ qTot → R1 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.chDone)
        (.cons s (.cons bOut .nil))) →
    (∀ pv s (y : Bool), RP pv s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.resume)
        (.cons s (.cons pv (.cons y .nil)))) →
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.handlePost)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (Computational.Proofs.ReductionDsl.OpQuery.liftC _ _ (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) R.finish)
        (.cons s (.cons bOut (.cons y .nil)))) →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).init (.cons () .nil) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
    (∀ m s (bOut : Bool), m ≤ qTot → R1 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).chDone
        (.cons s (.cons bOut .nil))) ∧
    (∀ pv s (y : Bool), RP pv s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).resume
        (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ∧
    (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A (liftPureRed2 MP R).finish
        (.cons s (.cons bOut (.cons y .nil)))) :=
  fun hInit hPre hCh hRes hPost hFin =>
    ⟨(compFitsW_liftPureRed2_init_iff MP R A _).2 hInit,
     fun m t s ht hm h1 => (compFitsW_liftPureRed2_handlePre_iff MP R A _).2 (hPre m t s ht hm h1),
     fun m s bOut hm h1 => (compFitsW_liftPureRed2_chDone_iff MP R A _).2 (hCh m s bOut hm h1),
     fun pv s y hP => (compFitsW_liftPureRed2_resume_iff MP R A _).2 (hRes pv s y hP),
     fun m t s ht hm h2 => (compFitsW_liftPureRed2_handlePost_iff MP R A _).2 (hPost m t s ht hm h2),
     fun m s bOut y hm h2 => (compFitsW_liftPureRed2_finish_iff MP R A _).2 (hFin m s bOut y hm h2)⟩

private theorem guardPre_mem_gsupp_lower {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval
          ((haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre :
            Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
              (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
                (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
            (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧
        v = .inl (.inl (.inl (.inl ())), s)) :=
  guardPre_mem_gsupp_liftPureRed2 S ℓ w hw0 MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
      (rawPrefixRed S ℓ MP qep b qStart qDR qInst k))) A

private theorem guardPost_mem_gsupp_lower {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval
          ((haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost :
            Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
              (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
            (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧
        v = (.inl (.inl (.inl ())), s)) :=
  guardPost_mem_gsupp_liftPureRed2 S ℓ w hw0 MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
      (rawPrefixRed S ℓ MP qep b qStart qDR qInst k))) A

private theorem haltedPurePrefixRed2Sat_phases_of_lower {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    {R1 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {RP : Option ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {R2 : ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop} :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).init)
      (.cons () .nil) →
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    (∀ m s (bOut : Bool), m ≤ qTot → R1 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).chDone)
        (.cons s (.cons bOut .nil))) →
    (∀ pv s (y : Bool), RP pv s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).resume)
        (.cons s (.cons pv (.cons y .nil)))) →
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w hw0 (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).finish)
        (.cons s (.cons bOut (.cons y .nil)))) →
    HaltedPurePrefixRed2SatPhasesCompFitsW S ℓ MP qep w nIO hw0 A b qStart qDR qInst k qTot
      R1 RP R2 :=
  liftPureRed2_phases_of_lower S ℓ w nIO hw0 MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
      (rawPrefixRed S ℓ MP qep b qStart qDR qInst k))) A qTot R1 RP R2

/-- Core 4 pure-`SOKPre` phases (`init`, `chDone`, `resume`, `finish`) `compFitsW` on lowered
`rawPrefixRed` (zero unfolding of `haltedPurePrefixRed2Sat`). -/
private theorem sat_pure4_compFitsW {Pt : Type} [BitCodec Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    let R0 := rawPrefixRed S ℓ MP qep b qStart qDR qInst k
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) R0.init) (.cons () .nil) ∧
    (∀ m s (bOut : Bool), m ≤ qTot →
      PrefixReach1 S ℓ nIO b qStart qTot m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) R0.chDone) (.cons s (.cons bOut .nil))) ∧
    (∀ pv s (y : Bool),
      (∃ t₀, PrefixReachP S ℓ nIO b qStart qTot t₀ pv s) →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) R0.resume)
        (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m s (bOut y : Bool), m ≤ qTot →
      PrefixReach2 S ℓ nIO b qStart qTot m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) R0.finish)
        (.cons s (.cons bOut (.cons y .nil)))) := by
  intro nIO qDR qInst qTot R0
  have hbOn : (onlineClampedBudget b).q_total ≤ b.q_total := Nat.min_le_right b.q_on b.q_total
  have h2q191 : 2 * qTot + 2 ≤ 2 ^ 191 := by
    have := four_qTot_add_five_le_144 H
    have h144 : (2 ^ 144 : ℕ) ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hInitSOK : SOKPre w ℓ capS MP (hwPos hWin) (.cons () .nil) R0.init
      ((), prefixStepShp S ℓ Pt qStart nIO 0) := by
    dsimp only [R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted]
    exact sokPre_ret_pair
      (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩)
      (sokPre_ret_pair
        (sokPre_emptyDrvStateHaltedE MP H hcap8ℓ hcapFit
          (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩))
        (sokPre_of_qFree_ret rfl fun _ _ _ =>
          ⟨trivial, Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩))
  have hChSOK : ∀ m, SOKPre w ℓ capS MP (hwPos hWin)
      (.cons (prefixStepShp S ℓ Pt qStart nIO (qTot - m)) (.cons () .nil)) R0.chDone
      ((2, 256), ((2, 256), (1, 256))) := fun m => by
    dsimp only [R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted]
    exact sokPre_defaultPrefixCtxHaltedE MP H hcap8ℓ hcapFit
  have hResSOK : SOKPre w ℓ capS MP (hwPos hWin)
      (.cons (prefixStepShp S ℓ Pt qStart nIO (qTot + 1))
        (.cons (prefixPauseShp qStart) (.cons () .nil))) R0.resume
      (prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (qTot + 1)) := by
    dsimp only [R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted,
      prefixRespShp, Expr.v0, Expr.v1, Expr.v2]
    exact sokPre_ret_pair
      (sokPre_ret_inl (sokPre_ret_inr (sokPre_var MP H.hw0 _ (.succ .zero))))
      (sokPre_ret_pair
        (sokPre_drvSetBitHaltedE MP H hcap8ℓ hcapFit
          (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
          (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))
        (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
  have hFinSOK : ∀ m, m ≤ qTot → SOKPre w ℓ capS MP (hwPos hWin)
      (.cons (prefixStepShp S ℓ Pt qStart nIO (qTot + 1 + (qTot - m))) (.cons () (.cons () .nil)))
      R0.finish () := fun m hm => by
    have hu : qTot + 1 + (qTot - m) ≤ 2 * qTot + 2 := by omega
    dsimp only [R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted, Expr.v0,
      Expr.v1, Expr.v2]
    exact sokPre_finishPrefixHaltedClampedC MP H hcap8ℓ hcapFit hbOn hu
      (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
      (sokPre_var MP H.hw0 _ (.succ .zero))
      (sokPre_var MP H.hw0 _ (.succ (.succ .zero)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · revert hInitSOK
    generalize R0.init = cInit
    intro hSOK
    exact (sokPre_lowerPrefixOpC_ans hA hSOK (ρ := .cons () .nil)
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩).1
  · intro m s bOut hm hR1
    have hSOK := hChSOK m
    revert hSOK
    generalize R0.chDone = cCh
    intro hSOK
    have h1 := (prefixReach1_iff S ℓ nIO b qStart qTot m s).1 hR1
    have hu : qTot - m ≤ 2 * qTot + 2 := by omega
    have hSatG := satG_prefixStepShp_of_reach hS (by omega) h1.1 h1.2.2
    exact (sokPre_lowerPrefixOpC_ans hA hSOK (ρ := .cons s (.cons bOut .nil))
      ⟨valFitsW_prefixStepShp H hu hSatG, trivial, trivial⟩ ⟨hSatG, trivial, trivial⟩).1
  · intro pv s y ⟨t₀, hRP⟩
    revert hResSOK
    generalize R0.resume = cRes
    intro hSOK
    have h1 := (prefixReachP_iff S ℓ nIO b qStart qTot t₀ pv s).1 hRP
    have hu : qTot + 1 ≤ 2 * qTot + 2 := by omega
    have hSatG := satG_prefixStepShp_of_reach hS (by omega) h1.1.2 h1.2.2.2
    have hFitQ1 : Fits w (qStart + 1) := H.fits_linear (by omega)
    have hFitsPv : ValFitsW w (aEnc ℓ Pt) (.opt .nat) pv := by
      cases pv with
      | none => trivial
      | some idx => exact lt_of_le_of_lt h1.1.1 hFitQ1
    have hSatGPv : SatG ℓ Pt (.opt .nat) (prefixPauseShp qStart) pv := by
      cases pv with
      | none => trivial
      | some idx => exact h1.1.1
    exact (sokPre_lowerPrefixOpC_ans hA hSOK (ρ := .cons s (.cons pv (.cons y .nil)))
      ⟨valFitsW_prefixStepShp H hu hSatG, hFitsPv, trivial, trivial⟩
      ⟨hSatG, hSatGPv, trivial, trivial⟩).1
  · intro m s bOut y hm hR2
    have hSOK := hFinSOK m hm
    revert hSOK
    generalize R0.finish = cFin
    intro hSOK
    have h1 := (prefixReach2_iff S ℓ nIO b qStart qTot m s).1 hR2
    have hu : qTot + 1 + (qTot - m) ≤ 2 * qTot + 2 := by omega
    have hSatG := satG_prefixStepShp_of_reach hS (by omega) h1.1 h1.2.2
    exact (sokPre_lowerPrefixOpC_ans hA hSOK (ρ := .cons s (.cons bOut (.cons y .nil)))
      ⟨valFitsW_prefixStepShp H hu hSatG, trivial, trivial, trivial⟩
      ⟨hSatG, trivial, trivial, trivial⟩).1

private theorem wireEval_caseSum {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ : List (Ty S)}
    {a b t : Ty S} (e : Expr O Γ (.sum a b)) (k₁ : Comp O I (a :: Γ) t)
    (k₂ : Comp O I (b :: Γ) t) (ρ : Env Γ) :
    wireEval (.caseSum e k₁ k₂) ρ =
      match e.eval ρ with
      | Sum.inl x => wireEval k₁ (.cons x ρ)
      | Sum.inr y => wireEval k₂ (.cons y ρ) := rfl

private theorem wireEval_ite {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ : List (Ty S)}
    {t : Ty S} (c : Expr O Γ .bool) (k₁ k₂ : Comp O I Γ t) (ρ : Env Γ) :
    wireEval (.ite c k₁ k₂) ρ = if c.eval ρ then wireEval k₁ ρ else wireEval k₂ ρ := rfl

private theorem wireEval_bind {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ : List (Ty S)}
    {a b : Ty S} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = wireEval c ρ >>= fun x => wireEval k (.cons x ρ) := rfl

private theorem wireEval_ret {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ : List (Ty S)}
    {a : Ty S} (e : Expr O Γ a) (ρ : Env Γ) :
    wireEval (.ret (I := I) e) ρ = pure (e.eval ρ) := rfl

private theorem compFitsW_and_gsupp_caseSum_inl {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {k₁ : Comp O I (a :: Γ) t} {k₂ : Comp O I (b :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop} {x : a.denote}
    (hEnv : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ) (hx : e.eval ρ = Sum.inl x)
    (h1 : compFitsW w enc A k₁ (.cons x ρ) ∧
      ∀ v ∈ gsupp I A (wireEval k₁ (.cons x ρ)), P v) :
    compFitsW w enc A (.caseSum e k₁ k₂) ρ ∧
      ∀ v ∈ gsupp I A (wireEval (.caseSum e k₁ k₂) ρ), P v := by
  refine ⟨compFitsW_caseSumE hEnv he
      (fun x' hx' _ => by rw [hx] at hx'; injection hx' with hEq; subst hEq; exact h1.1)
      (fun _ hy => by rw [hx] at hy; cases hy),
    fun v hv => h1.2 v (by simpa only [wireEval, hx] using hv)⟩

private theorem compFitsW_and_gsupp_caseSum_inr {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {k₁ : Comp O I (a :: Γ) t} {k₂ : Comp O I (b :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop} {y : b.denote}
    (hEnv : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ) (hy : e.eval ρ = Sum.inr y)
    (h2 : compFitsW w enc A k₂ (.cons y ρ) ∧
      ∀ v ∈ gsupp I A (wireEval k₂ (.cons y ρ)), P v) :
    compFitsW w enc A (.caseSum e k₁ k₂) ρ ∧
      ∀ v ∈ gsupp I A (wireEval (.caseSum e k₁ k₂) ρ), P v := by
  refine ⟨compFitsW_caseSumE hEnv he
      (fun _ hx => by rw [hy] at hx; cases hx)
      (fun y' hy' _ => by rw [hy] at hy'; injection hy' with hEq; subst hEq; exact h2.1),
    fun v hv => h2.2 v (by simpa only [wireEval, hy] using hv)⟩

private theorem compFitsW_and_gsupp_ite {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S}
    {c : Expr O Γ .bool} {k₁ k₂ : Comp O I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (hc : exprFitsW w enc c ρ)
    (hT : c.eval ρ = true → compFitsW w enc A k₁ ρ ∧ ∀ v ∈ gsupp I A (wireEval k₁ ρ), P v)
    (hF : c.eval ρ = false → compFitsW w enc A k₂ ρ ∧ ∀ v ∈ gsupp I A (wireEval k₂ ρ), P v) :
    compFitsW w enc A (.ite c k₁ k₂) ρ ∧
      ∀ v ∈ gsupp I A (wireEval (.ite c k₁ k₂) ρ), P v := by
  refine ⟨compFitsW_iteE hc (fun ht => (hT ht).1) (fun hf => (hF hf).1), fun v hv => ?_⟩
  cases hb : c.eval ρ
  · exact (hF hb).2 v (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hv)
  · exact (hT hb).2 v (by simpa only [wireEval, hb, ↓reduceIte] using hv)

private theorem compFitsW_and_gsupp_bind_ret {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {a b : Ty S}
    {c : Comp O I Γ a} {e : Expr O (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hEnv : EnvFitsW w enc ρ)
    (hFits : compFitsW w enc A c ρ)
    (he : ∀ x, x ∈ gsupp I A (wireEval c ρ) → EnvFitsW w enc (.cons x ρ) →
      exprFitsW w enc e (.cons x ρ))
    (hPost : ∀ x ∈ gsupp I A (wireEval c ρ), P (e.eval (.cons x ρ))) :
    compFitsW w enc A (.bind c (.ret e)) ρ ∧
      ∀ v ∈ gsupp I A (wireEval (.bind c (.ret e)) ρ), P v := by
  refine ⟨compFitsW_bindE hEnv hFits fun x hx hEnv' => compFitsW_retE (he x hx hEnv'),
    fun v hv => ?_⟩
  obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
  have hEq := mem_gsupp_pure hv'
  subst hEq
  exact hPost x hx

private theorem compFitsW_and_gsupp_bind_ret_lower_eq
    {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {c₁ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ a}
    {c₂ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₂ a}
    {e : Expr (KO ℓ MP) (a :: Γ₂) b}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {P : b.denote → Prop}
    (hEnv : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ₁)
    (hFits : compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) (lowerPrefixOpC ℓ Pt MP w hw0 c₁) ρ₁)
    (hΓ : Γ₁ = Γ₂)
    (he : ∀ x, x ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ₂) →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons x ρ₂) →
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) e (.cons x ρ₂))
    (hPost : ∀ x ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₁) ρ₁), P (e.eval (.cons x (hΓ ▸ ρ₁))))
    (hc : hΓ ▸ c₁ = c₂) (hρ : hΓ ▸ ρ₁ = ρ₂) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (.bind (lowerPrefixOpC ℓ Pt MP w hw0 c₂) (.ret e)) ρ₂ ∧
    ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (.bind (lowerPrefixOpC ℓ Pt MP w hw0 c₂) (.ret e)) ρ₂), P v := by
  subst hΓ; subst hc; subst hρ
  exact compFitsW_and_gsupp_bind_ret hEnv hFits he hPost

private theorem sokPre_lowerPrefixOpC_conj_eq
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {w ℓ capS : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c₁ c₂ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {U : Shp τ} {P : τ.denote → Prop}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS g x y)
    {ρ₁ ρ₂ : Env Γ}
    (hSOK : SOKPre w ℓ capS MP hw0 ε c₁ U)
    (hEnv : EnvFitsW w (aEnc ℓ Pt) ρ₁) (hSat : EnvSatG ℓ Pt ε ρ₁)
    (hc : c₁ = c₂) (hρ : ρ₁ = ρ₂)
    (hPost : ∀ v, SatG ℓ Pt τ U v → P v) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ₂ ∧
      ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ₂), P v := by
  subst hc; subst hρ
  have h := sokPre_lowerPrefixOpC_ans hA hSOK hEnv hSat
  exact ⟨h.1, fun v hv => hPost v (h.2 v hv)⟩

private theorem prefixHandlePreHalted_eq_rawPrefixRed {Pt : Type} (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    prefixHandlePreHalted
        (prefixSubsClamped S ℓ MP qStart
          (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
        (onlineClampedBudget b) qStart qInst qep
        (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))) =
      (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre := rfl

private theorem prefixHandlePostHalted_eq_rawPrefixRed {Pt : Type} (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    prefixHandlePostHalted
        (prefixSubsClamped S ℓ MP qStart
          (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
        (onlineClampedBudget b) qStart qInst qep
        (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))) =
      (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost := rfl

private theorem lowerPrefixOpC_conj_of_eq {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {ρ : Env Γ} {P₁ P₂ : τ.denote → Prop}
    (hc : c₂ = c₁)
    (hP : ∀ res, P₂ res → P₁ res)
    (h : compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ ∧
      ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ), P₂ res) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) (lowerPrefixOpC ℓ Pt MP w hw0 c₁) ρ ∧
      ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₁) ρ), P₁ res := by
  subst hc
  exact ⟨h.1, fun res hres => hP res (h.2 res hres)⟩

private theorem drReach_tight_step {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u u' : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2) (hu' : u + 1 = u')
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u) (ρ.get (.succ .zero)))
    (hSem : PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (hTight : GsTight S ℓ u (ρ.get (.succ .zero))) :
    ∀ y ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
          (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
          (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))) ρ),
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u') y.2 ∧
        GsTight S ℓ u' y.2 := by
  subst hu'
  have h := haltedStepLocalSmGenC_prefixReachShp_tight MP hWin H hA hu (Γ' := Γ')
  dsimp only [PSuppNF, CSuppNF] at h
  exact h ρ ⟨hShp, hSem, hGs, hTight⟩

private theorem forall_mem_and_left {α : Type*} {s : Set α} {P Q : α → Prop}
    (h : ∀ y ∈ s, P y ∧ Q y) : ∀ y ∈ s, P y := fun y hy => (h y hy).1

private theorem gsupp_lowerPrefixOpC_forall_of_eq {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {ρ : Env Γ} {P₁ P₂ : τ.denote → Prop}
    (hc : c₂ = c₁)
    (hP : ∀ res, P₂ res → P₁ res)
    (h : ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₂) ρ), P₂ res) :
    ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₁) ρ), P₁ res := by
  subst hc
  exact fun res hres => hP res (h res hres)

private theorem drReach_tight_step_shp {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u u' : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2) (hu' : u + 1 = u')
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u) (ρ.get (.succ .zero)))
    (hSem : PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (hTight : GsTight S ℓ u (ρ.get (.succ .zero))) :
    ∀ y ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
          (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
          (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))) ρ),
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u') y.2 :=
  forall_mem_and_left (drReach_tight_step MP hWin H hA hu hu' (Γ' := Γ') ρ hShp hSem hGs hTight)

set_option maxHeartbeats 800000 in
/-- Core Stage-1 `Rp.handlePre` step closer (unified for both canonical `hDrFits`/`hDrShp` and
tight `GsTight`-preserving modes). -/
private theorem sat_handlePre_step {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y)
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
      (prefixQTot b qStart qs - (m + 1))) s)
    (hSem : PrefixStateSem S ℓ b qStart (prefixQTot b qStart qs - (m + 1)) s)
    (_hGs : KindGsInv S ℓ s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    {cDr : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])
      (.prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt)))
        (PrefixExecSigmaTy S ℓ Pt))}
    (hcDr : cDr = haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
      (Γ := stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]) .v1 (.fst .v0) (.snd .v0))
    (hDrFits : ∀ (v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote),
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr v →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])) →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cDr)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])))
    (hDrShp : ∀ (v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote),
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr v →
      ∀ y ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cDr)
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))),
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
          (prefixQTot b qStart qs - m)) y.2) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    let ρ := (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
      Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q])
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre) ρ ∧
      ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre) ρ),
        match res with
        | .inl rs => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot - m)) rs.2
        | .inr cp => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1)) cp.2.2 := by
  intro nIO qDR qInst qTot ρ
  let u := qTot - (m + 1)
  have hu1 : u + 1 = qTot - m := by omega
  have huBound : u ≤ 2 * qTot + 2 := by omega
  have hE191 : 4 * (u + 1) + 4 ≤ 2 ^ 191 := by
    have := four_qTot_add_five_le_144 H
    have h144 : (2 ^ 144 : ℕ) ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hbOn : (onlineClampedBudget b).q_total ≤ b.q_total := Nat.min_le_right b.q_on b.q_total
  have hSatG := satG_prefixStepShp_of_reach hS (by omega) hShp hSem
  have hFitsS := valFitsW_prefixStepShp H huBound hSatG
  have hFitsQ := valFitsW_qenc_of_qIn hS H ht
  have hEnv0 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ := ⟨hFitsS, hFitsQ, trivial⟩
  suffices hMain :
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (prefixHandlePreHalted
            (prefixSubsClamped S ℓ MP qStart
              (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
            (onlineClampedBudget b) qStart qInst qep
            (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))) ρ ∧
        ∀ res ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (prefixHandlePreHalted
              (prefixSubsClamped S ℓ MP qStart
                (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
              (onlineClampedBudget b) qStart qInst qep
              (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))) ρ),
          match res with
          | .inl rs => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot - m)) rs.2
          | .inr cp => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1)) cp.2.2 by
    exact lowerPrefixOpC_conj_of_eq
      (prefixHandlePreHalted_eq_rawPrefixRed S ℓ MP qep b qStart qDR qInst k)
      (fun res h => by cases res <;> exact h) hMain
  dsimp only [prefixHandlePreHalted, Expr.v0, Expr.v1, Expr.v2]
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var (.succ .zero)) _ _ rfl]
  rcases t with (kq | cq) | ⟨idx, sq⟩
  · -- Arm 1: `keyInd` query
    have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)) =
        .inl (.inl (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    set kqV := _root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq
    have hSatKq := satG_keyIndQenc_of_qIn (Pt := Pt) hS ht
    have hFitsKq : ValFitsW w (aEnc ℓ Pt) _ kqV := by
      have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
    let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] := Env.cons (Sum.inl kqV) ρ
    let ρ2 := Env.cons kqV ρ1
    have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ1 := ⟨hFitsKq, hFitsS, hFitsQ, trivial⟩
    have hEnv2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨hFitsKq, hFitsKq, hFitsS, hFitsQ, trivial⟩
    let ε2 : AEnv [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] :=
      .cons (wireTightShp ℓ (2 ^ 32) 0 nIO
          (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))
        (.cons (wireTightShp ℓ (2 ^ 32) 0 nIO
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
          (.cons (prefixStepShp S ℓ Pt qStart nIO u)
            (.cons (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.qencTightShp
              S ℓ w nIO Pt) .nil)))
    have hKiSOK' : SOKPre w ℓ capS MP H.hw0 ε2
        (.bind (prefixKiStepHaltedC
            (prefixSubsClamped S ℓ MP qStart
              (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
            (onlineClampedBudget b) (.var (.succ (.succ .zero))) (.var .zero))
          (.ret (.inl (u := .prod (prefixCtxT (ℓ := ℓ) (Pt := Pt))
            (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))) (.var .zero))))
        ((prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (u + 1)),
         (((2, 256), ((2, 256), (1, 256))),
          (prefixPauseShp qStart, prefixStepShp S ℓ Pt qStart nIO (u + 1)))) := by
      refine sokPre_bind
        (sokPre_prefixKiStepHaltedC MP H hcap8ℓ hcapFit hbOn huBound
          (sokPre_var MP H.hw0 ε2 (.succ (.succ .zero)))
          (sokPre_var MP H.hw0 ε2 .zero)) ?_
      exact sokPre_ret_inl (sokPre_var MP H.hw0 _ .zero)
    have hSatQ := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.satG_qenc_of_qIn
      (Pt := Pt) (w := w) hS ht
    have hSatEnv2 : EnvSatG ℓ Pt ε2 ρ2 := ⟨hSatKq, hSatKq, hSatG, hSatQ, trivial⟩
    refine compFitsW_and_gsupp_caseSum_inl hEnv0 trivial
      (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
    rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl]
    refine compFitsW_and_gsupp_caseSum_inl hEnv1 trivial rfl ?_
    refine sokPre_lowerPrefixOpC_conj_eq hA hKiSOK' hEnv2 hSatEnv2 rfl rfl fun res hSatRes => ?_
    rcases res with ⟨r, s'⟩ | cp
    · exact hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
    · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (by omega))
        (sat_prefixReachShp_of_satG hE191 hSatRes.2.2)
  · -- Arm 2: `startDR sid` query
    cases cq with
    | startDR sid =>
      have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr (.startDR sid))) =
          .inl (.inr (_root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid)) :=
        e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
      set sidVal := _root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid
      have hSatSid := satG_sidV_of_setupFits32 (Pt := Pt) (ℓ := ℓ) hS sid
      have hFitsSid : ValFitsW w (aEnc ℓ Pt) _ sidVal := by
        have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
      let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] := Env.cons (Sum.inr sidVal) ρ
      let ρ2 := Env.cons sidVal ρ1
      have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ1 := ⟨hFitsSid, hFitsS, hFitsQ, trivial⟩
      have hEnv2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨hFitsSid, hFitsSid, hFitsS, hFitsQ, trivial⟩
      let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
      let bOn : QueryBudget := { b with q_total := min b.q_on b.q_total }
      let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
      have hnInstLe : nInst ≤ qStart := Nat.min_le_left _ _
      have hkMinLe : min k nInst ≤ qStart := (Nat.min_le_right k nInst).trans hnInstLe
      have hFitKMin : Fits w (min k nInst) := H.fits_linear (by omega)
      have hSatQ := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.satG_qenc_of_qIn
        (Pt := Pt) (w := w) hS ht
      let ε2 : AEnv [sidT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] :=
        .cons (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
          (.cons (wireTightShp ℓ (2 ^ 32) 0 nIO
              (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
            wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
              (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
            (.cons (prefixStepShp S ℓ Pt qStart nIO u)
              (.cons (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.qencTightShp
                S ℓ w nIO Pt) .nil)))
      have hStartSOK : SOKPre w ℓ capS MP H.hw0 ε2
          (.bind (subs0.localStartHaltedC bOn qStart true
              (.var (.succ (.succ .zero))) (.var .zero))
            (.bind
              (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst (.var .zero)) (.fst (.snd (.var .zero))))
              (.caseSum (.var .zero)
                (.ret (.inl (.pair (.inl (.inr (.fst (.var .zero))))
                  (.pair (.snd (.var .zero)) (.snd (.snd (.var (.succ (.succ .zero)))))))))
                (.ret (.inr (.pair (.fst (.var .zero))
                  (.pair (.fst (.snd (.var .zero)))
                    (.pair (.snd (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero)))))))))))))
          ((prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (u + 1)),
           (((2, 256), ((2, 256), (1, 256))),
            (prefixPauseShp qStart, prefixStepShp S ℓ Pt qStart nIO (u + 1)))) := by
        refine sokPre_bind
          (sokPre_localStartHaltedClampedC MP H hcap8ℓ hcapFit true hbOn
            (sokPre_var MP H.hw0 ε2 (.succ (.succ .zero)))
            (sokPre_var MP H.hw0 ε2 .zero)) ?_
        refine sokPre_bind
          (sokPre_promoteSlotKC_clamped MP H hcap8ℓ hcapFit hnInstLe hkMinLe
            (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨hFitKMin, le_rfl⟩)
            (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
            (sokPre_ret_fst (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))) ?_
        dsimp only [prefixRespShp, prefixStepShp]
        exact sokPre_caseSum_any (sokPre_var MP H.hw0 _ .zero)
          (sokPre_ret_inl (sokPre_ret_pair
            (sokPre_ret_inl (sokPre_ret_inr (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))))
            (sokPre_ret_pair (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))
              (sokPre_ret_snd (sokPre_ret_snd (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))))))
          (sokPre_ret_inr (sokPre_ret_pair (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
            (sokPre_ret_pair (sokPre_ret_fst (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
              (sokPre_ret_pair (sokPre_ret_snd (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
                (sokPre_ret_snd (sokPre_ret_snd (sokPre_var MP H.hw0 _ (.succ (.succ .zero)))))))))
      have hSatEnv2 : EnvSatG ℓ Pt ε2 ρ2 := ⟨hSatSid, hSatSid, hSatG, hSatQ, trivial⟩
      refine compFitsW_and_gsupp_caseSum_inl hEnv0 trivial
        (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
      rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl]
      refine compFitsW_and_gsupp_caseSum_inr hEnv1 trivial rfl ?_
      refine sokPre_lowerPrefixOpC_conj_eq hA hStartSOK hEnv2 hSatEnv2
        (by dsimp only [prefixSubsClamped, subs0, bOn, nInst, onlineClampedBudget]; rfl) rfl
        fun res hSatRes => ?_
      rcases res with ⟨r, s'⟩ | cp
      · exact hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
      · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (by omega))
          (sat_prefixReachShp_of_satG hE191 hSatRes.2.2)
  · -- Arm 3: local DR `sm` query (`haltedStepLocalSmGenC`)
    have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨idx, sq⟩) =
        .inr (min idx (2 ^ (w - 2)), _root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq) :=
      e2eTargetGameCodecSat_qenc_inr S ℓ Pt w idx sq
    set v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote :=
      (min idx (2 ^ (w - 2)), _root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq)
    have hFitsV : ValFitsW w (@sEnc (atomicSig ℓ Pt) _) _ v := by
      have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
    have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])) :=
      ⟨hFitsV, hFitsS, hFitsV, trivial⟩
    have hDrF := hDrFits v hqEq hEnv1
    have hDrS := hDrShp v hqEq
    refine compFitsW_and_gsupp_caseSum_inr hEnv0 trivial
      (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
    rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl]
    exact compFitsW_and_gsupp_bind_ret_lower_eq hEnv1 hDrF rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun y hy => hDrS y hy)
      (by rw [hcDr]; dsimp only [prefixSubsClamped, prefixSubprogramsHalted, onlineClampedBudget, stOps, qInst]; rfl)
      (by dsimp only [ρ]; rw [hqEq]; rfl)

set_option maxHeartbeats 800000 in
/-- Core Stage-2 `Rp.handlePost` step closer (unified for both canonical and tight modes). -/
private theorem sat_handlePost_step {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y)
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
      (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)))) s)
    (hSem : PrefixStateSem S ℓ b qStart
      (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1))) s)
    (_hGs : KindGsInv S ℓ s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    {cDr : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])
      (.prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt)))
        (PrefixExecSigmaTy S ℓ Pt))}
    (hcDr : cDr = haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
      (Γ := stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]) .v1 (.fst .v0) (.snd .v0))
    (hDrFits : ∀ (v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote),
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr v →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])) →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cDr)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])))
    (hDrShp : ∀ (v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote),
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr v →
      ∀ y ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cDr)
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))),
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
          (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m))) y.2) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    let ρ := (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
      Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q])
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost) ρ ∧
      ∀ rs ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost) ρ),
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1 + (qTot - m))) rs.2 := by
  intro nIO qDR qInst qTot ρ
  let u := qTot + 1 + (qTot - (m + 1))
  have hu1 : u + 1 = qTot + 1 + (qTot - m) := by omega
  have huBound : u ≤ 2 * qTot + 2 := by omega
  have hE191 : 4 * (u + 1) + 4 ≤ 2 ^ 191 := by
    have := four_qTot_add_five_le_144 H
    have h144 : (2 ^ 144 : ℕ) ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hbOn : (onlineClampedBudget b).q_total ≤ b.q_total := Nat.min_le_right b.q_on b.q_total
  have hSatG := satG_prefixStepShp_of_reach hS (by omega) hShp hSem
  have hFitsS := valFitsW_prefixStepShp H huBound hSatG
  have hFitsQ := valFitsW_qenc_of_qIn hS H ht
  have hEnv0 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ := ⟨hFitsS, hFitsQ, trivial⟩
  have hSatQ := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.satG_qenc_of_qIn
    (Pt := Pt) (w := w) hS ht
  suffices hMain :
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (prefixHandlePostHalted
            (prefixSubsClamped S ℓ MP qStart
              (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
            (onlineClampedBudget b) qStart qInst qep
            (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))) ρ ∧
        ∀ rs ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (prefixHandlePostHalted
              (prefixSubsClamped S ℓ MP qStart
                (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
              (onlineClampedBudget b) qStart qInst qep
              (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))) ρ),
          Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1 + (qTot - m))) rs.2 by
    exact lowerPrefixOpC_conj_of_eq
      (prefixHandlePostHalted_eq_rawPrefixRed S ℓ MP qep b qStart qDR qInst k)
      (fun _ h => h) hMain
  dsimp only [prefixHandlePostHalted, Expr.v0, Expr.v1, Expr.v2]
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var (.succ .zero)) _ _ rfl]
  rcases t with (kq | cq) | ⟨idx, sq⟩
  · -- Arm 1: `keyInd` query
    have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)) =
        .inl (.inl (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) :=
      e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    set kqV := _root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq
    have hSatKq := satG_keyIndQenc_of_qIn (Pt := Pt) hS ht
    have hFitsKq : ValFitsW w (aEnc ℓ Pt) _ kqV := by
      have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
    let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] := Env.cons (Sum.inl kqV) ρ
    let ρ2 := Env.cons kqV ρ1
    have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ1 := ⟨hFitsKq, hFitsS, hFitsQ, trivial⟩
    have hEnv2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨hFitsKq, hFitsKq, hFitsS, hFitsQ, trivial⟩
    let ε2 : AEnv [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] :=
      .cons (wireTightShp ℓ (2 ^ 32) 0 nIO
          (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))
        (.cons (wireTightShp ℓ (2 ^ 32) 0 nIO
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
          wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
          (.cons (prefixStepShp S ℓ Pt qStart nIO u)
            (.cons (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.qencTightShp
              S ℓ w nIO Pt) .nil)))
    have hKiSOK : SOKPre w ℓ capS MP H.hw0 ε2
        (prefixKiStepHaltedC
          (prefixSubsClamped S ℓ MP qStart
            (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
          (onlineClampedBudget b) (.var (.succ (.succ .zero))) (.var .zero))
        (prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (u + 1)) :=
      sokPre_prefixKiStepHaltedC MP H hcap8ℓ hcapFit hbOn huBound
        (sokPre_var MP H.hw0 ε2 (.succ (.succ .zero)))
        (sokPre_var MP H.hw0 ε2 .zero)
    have hSatEnv2 : EnvSatG ℓ Pt ε2 ρ2 := ⟨hSatKq, hSatKq, hSatG, hSatQ, trivial⟩
    refine compFitsW_and_gsupp_caseSum_inl hEnv0 trivial
      (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
    rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl]
    refine compFitsW_and_gsupp_caseSum_inl hEnv1 trivial rfl ?_
    exact sokPre_lowerPrefixOpC_conj_eq hA hKiSOK hEnv2 hSatEnv2 rfl rfl fun _ hSatRes =>
      hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
  · -- Arm 2: `startDR sid` query (`bm = false`)
    cases cq with
    | startDR sid =>
      have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr (.startDR sid))) =
          .inl (.inr (_root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid)) :=
        e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
      set sidVal := _root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid
      have hSatSid := satG_sidV_of_setupFits32 (Pt := Pt) (ℓ := ℓ) hS sid
      have hFitsSid : ValFitsW w (aEnc ℓ Pt) _ sidVal := by
        have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
      let ρ1 : Env [.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] := Env.cons (Sum.inr sidVal) ρ
      let ρ2 := Env.cons sidVal ρ1
      have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ1 := ⟨hFitsSid, hFitsS, hFitsQ, trivial⟩
      have hEnv2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨hFitsSid, hFitsSid, hFitsS, hFitsQ, trivial⟩
      let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
      let bOn : QueryBudget := { b with q_total := min b.q_on b.q_total }
      let ε2 : AEnv [sidT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] :=
        .cons (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
            (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
          (.cons (wireTightShp ℓ (2 ^ 32) 0 nIO
              (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)),
            wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
              (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
            (.cons (prefixStepShp S ℓ Pt qStart nIO u)
              (.cons (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.qencTightShp
                S ℓ w nIO Pt) .nil)))
      have hStartSOK : SOKPre w ℓ capS MP H.hw0 ε2
          (.bind (subs0.localStartHaltedC bOn qStart false
              (.var (.succ (.succ .zero))) (.var .zero))
            (.ret (.pair (.inl (.inr (.fst (.var .zero)))) (.snd (.var .zero)))))
          (prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (u + 1)) := by
        refine sokPre_bind
          (sokPre_localStartHaltedClampedC MP H hcap8ℓ hcapFit false hbOn
            (sokPre_var MP H.hw0 ε2 (.succ (.succ .zero)))
            (sokPre_var MP H.hw0 ε2 .zero)) ?_
        dsimp only [prefixRespShp]
        exact sokPre_ret_pair
          (sokPre_ret_inl (sokPre_ret_inr (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))))
          (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero))
      have hSatEnv2 : EnvSatG ℓ Pt ε2 ρ2 := ⟨hSatSid, hSatSid, hSatG, hSatQ, trivial⟩
      refine compFitsW_and_gsupp_caseSum_inl hEnv0 trivial
        (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
      rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl]
      refine compFitsW_and_gsupp_caseSum_inr hEnv1 trivial rfl ?_
      exact sokPre_lowerPrefixOpC_conj_eq hA hStartSOK hEnv2 hSatEnv2
        (by dsimp only [prefixSubsClamped, subs0, bOn, onlineClampedBudget]; rfl) rfl
        fun _ hSatRes => hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
  · -- Arm 3: `sm` query — `.ite (.eqN (.fst .v0) (.nat (min k nInst))) extSmStep localDrStep`
    have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨idx, sq⟩) =
        .inr (min idx (2 ^ (w - 2)), _root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq) :=
      e2eTargetGameCodecSat_qenc_inr S ℓ Pt w idx sq
    set v : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote :=
      (min idx (2 ^ (w - 2)), _root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
    let bOn : QueryBudget := { b with q_total := min b.q_on b.q_total }
    let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
    have hnInstLe : nInst ≤ qStart := Nat.min_le_left _ _
    have hkMinLe : min k nInst ≤ qStart := (Nat.min_le_right k nInst).trans hnInstLe
    have hFitKMin : Fits w (min k nInst) := H.fits_linear (by omega)
    have hFitsV : ValFitsW w (@sEnc (atomicSig ℓ Pt) _) _ v := by
      have hfq := hFitsQ; rw [hqEq] at hfq; exact hfq
    have hEnv1 : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])) :=
      ⟨hFitsV, hFitsS, hFitsV, trivial⟩
    have hSatSq := satG_smQenc_of_qIn (Pt := Pt) ht
    let ε1 : AEnv (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]) :=
      .cons (2 ^ (w - 2), wireTightShp ℓ (2 ^ 32) 0 nIO (smQT (ℓ := ℓ) (Pt := Pt)))
        (.cons (prefixStepShp S ℓ Pt qStart nIO u)
          (.cons (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp.qencTightShp
            S ℓ w nIO Pt) .nil))
    have hExtSOK : SOKPre w ℓ capS MP H.hw0 ε1
        (.bind (subs0.extSmStepC bOn qStart (.nat (min k nInst))
            (.fst (.var (.succ .zero))) (.snd (.var .zero)))
          (.ret (.pair (.inr (.fst (.var .zero)))
            (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))))))
        (prefixRespShp w ℓ qStart nIO capS S Pt, prefixStepShp S ℓ Pt qStart nIO (u + 1)) := by
      refine sokPre_bind
        (sokPre_extSmStepHaltedC MP H hcap8ℓ hcapFit hbOn hnInstLe hkMinLe
          (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨hFitKMin, le_rfl⟩)
          (sokPre_ret_fst (sokPre_var MP H.hw0 ε1 (.succ .zero)))
          (sokPre_ret_snd (sokPre_var MP H.hw0 ε1 .zero))) ?_
      dsimp only [prefixRespShp, prefixStepShp]
      exact sokPre_ret_pair
        (sokPre_ret_inr (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero)))
        (sokPre_ret_pair
          (sokPre_mono (drvStepShp_mono S ℓ qStart nIO Pt (Nat.le_succ u))
            (sokPre_ret_snd (sokPre_var MP H.hw0 _ .zero)))
          (sokPre_mono
            (U₁ := (min (qStart + 1) u, sessHStepShp ℓ u Pt))
            ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
            (sokPre_ret_snd (sokPre_var MP H.hw0 _ (.succ (.succ .zero))))))
    have hSatEnv1 : EnvSatG ℓ Pt ε1
        (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
          Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q])) :=
      ⟨⟨Nat.min_le_right _ _, hSatSq⟩, hSatG, by simpa only [hqEq] using hSatQ, trivial⟩
    have hDrF := hDrFits v hqEq hEnv1
    have hDrS := hDrShp v hqEq
    refine compFitsW_and_gsupp_caseSum_inr hEnv0 trivial
      (by dsimp only [ρ, Expr.eval, Env.get]; exact hqEq) ?_
    rw [lowerPrefixOpC_ite_of_qFree ℓ Pt MP w (hwPos hWin) _ _ _ rfl]
    refine compFitsW_and_gsupp_ite ?_
      (fun _ =>
        sokPre_lowerPrefixOpC_conj_eq hA hExtSOK hEnv1 hSatEnv1
          (by dsimp only [prefixSubsClamped, subs0, bOn, nInst, onlineClampedBudget]; rfl)
          (by dsimp only [ρ]; rw [hqEq]; rfl)
          fun _ hSatRes => hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2)
      (fun _ => by
        rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl]
        exact compFitsW_and_gsupp_bind_ret_lower_eq hEnv1 hDrF rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun y hy => hDrS y hy)
          (by rw [hcDr]; dsimp only [prefixSubsClamped, prefixSubprogramsHalted, onlineClampedBudget, stOps, qInst]; rfl)
          (by dsimp only [ρ]; rw [hqEq]; rfl))
    exact ⟨trivial, hFitKMin⟩

end CoreClosers

/-! ## §4. Canonical API (`PrefixCanonicalInv` / `PrefixCanonicalPreInv`, under `8 * qTot + 13 ≤ 2 ^ 144`) -/

section CanonicalAPI

end CanonicalAPI

/-! ## §5. Unconditional Tight API (ZERO `8 * qTot + 13 ≤ 2 ^ 144` Ceiling Across All `64 ≤ w ≤ 192`) -/

section TightAPI

/-- **Stage-1 tight reachability invariant** (`PrefixReach1Inv` + `GsTight (qTot - m)`). -/
@[expose] def PrefixReach1Tight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot k : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReach1Inv S ℓ nIO b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s ∧
    GsTight S ℓ (qTot - m) s

/-- **Pause-boundary tight reachability invariant (`t`-indexed)**
(`PrefixReachPInv` + `GsTight (qTot + 1)`). -/
@[expose] def PrefixReachPTight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (t : (BhG S ℓ).Domain) (pv : Option ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s ∧
    GsTight S ℓ (qTot + 1) s

/-- **Pause-boundary tight reachability invariant (`∃ t`-packaged)**
(`PrefixReachPInvEx` + `GsTight (qTot + 1)`). -/
@[expose] def PrefixReachPTightEx (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (pv : Option ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReachPInvEx S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) pv s ∧
    GsTight S ℓ (qTot + 1) s

/-- **Stage-2 tight reachability invariant**
(`PrefixReach2Inv` + `GsTight (qTot + 1 + (qTot - m))`). -/
@[expose] def PrefixReach2Tight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s ∧
    GsTight S ℓ (qTot + 1 + (qTot - m)) s

private theorem mem_gsupp_wireEval_bind_iff {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {A : AnsPred I} {Γ : List (Ty S)}
    {a b : Ty S} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (y : b.denote) :
    y ∈ gsupp I A (wireEval (.bind c k) ρ) ↔
      ∃ x ∈ gsupp I A (wireEval c ρ), y ∈ gsupp I A (wireEval k (.cons x ρ)) := by
  rw [wireEval_bind]
  exact ⟨fun h => mem_gsupp_bind h, fun ⟨_, hx, hy⟩ => mem_gsupp_bind_of A hx hy⟩

private theorem mem_gsupp_wireEval_ret_iff {S : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S T} {A : AnsPred I} {Γ : List (Ty S)}
    {a : Ty S} (e : Expr O Γ a) (ρ : Env Γ) (y : a.denote) :
    y ∈ gsupp I A (wireEval (.ret e) ρ) ↔ y = e.eval ρ := by
  rw [wireEval_ret]
  exact ⟨fun h => mem_gsupp_pure h, fun h => h ▸ mem_gsupp_pure_self A (e.eval ρ)⟩

private theorem psuppNF_post_mono {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {Q Q' : Env Γ → τ.denote → Prop}
    (h : PSuppNF ℓ Pt MP w hw0 A P c Q)
    (hImp : ∀ ρ, P ρ → ∀ y, Q ρ y → Q' ρ y) :
    PSuppNF ℓ Pt MP w hw0 A P c Q' :=
  fun ρ hp y hy => hImp ρ hp y (h ρ hp y hy)

private theorem psuppNF_mono {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {Q Q' : Env Γ → τ.denote → Prop}
    (h : PSuppNF ℓ Pt MP w hw0 A P c Q)
    (hPre : ∀ ρ, P' ρ → P ρ)
    (hPost : ∀ ρ, P' ρ → ∀ y, Q ρ y → Q' ρ y) :
    PSuppNF ℓ Pt MP w hw0 A P' c Q' :=
  fun ρ hp y hy => hPost ρ hp y (h ρ (hPre ρ hp) y hy)

/-- Opaque-arm walker for `GsTight` preservation across `rawPrefixRed.handlePre`. -/
private theorem gsTight_handlePre_lower_for {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    {uNext uPause : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [_root_.ReductionDsl.keyIndQT S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)))
    (cStart : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      ((Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt)))
    (cProm : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [(Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt),
        sidT (ℓ := ℓ) (Pt := Pt) S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (((Ty.opt .nat).prod (drvTy S ℓ Pt)).sum
        ((prefixCtxT (ℓ := ℓ) (Pt := Pt)).prod ((Ty.opt .nat).prod (drvTy S ℓ Pt)))))
    (cSm : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])
      (.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (PrefixExecSigmaTy S ℓ Pt)))
    (hKi : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => ρ.get (.succ (.succ .zero)) = s) cKi
      (fun _ y => GsTight S ℓ uNext y.2))
    (hStart : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => ρ.get (.succ (.succ .zero)) = s) cStart
      (fun _ yStart => GsTight S ℓ uNext yStart.2))
    (hProm : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun (ρ : Env [(Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt),
        sidT (ℓ := ℓ) (Pt := Pt) S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) =>
        GsTight S ℓ uNext (ρ.get .zero).2) cProm
      (fun (ρ : Env [(Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt),
        sidT (ℓ := ℓ) (Pt := Pt) S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) yProm =>
        match yProm with
        | .inl p => GsTight S ℓ uNext (p.2, (ρ.get .zero).2.2)
        | .inr p => GsTight S ℓ uPause (p.2.2, (ρ.get .zero).2.2)))
    (hSm : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun (ρ : Env (stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])) => ρ.get (.succ .zero) = s)
      cSm
      (fun _ y => GsTight S ℓ uNext y.2)) :
    ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (.caseSum .v1
            (.caseSum .v0
              (.bind cKi (.ret (.inl .v0)))
              (.bind cStart
                (.bind cProm
                  (.caseSum .v0
                    (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
                    (.ret (.inr (.pair (.fst .v0)
                      (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))))
            (.bind cSm (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0)))))))
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      match v with
      | .inl rs => GsTight S ℓ uNext rs.2
      | .inr cp => GsTight S ℓ uPause cp.2.2 := by
  let q' : (e2eTargetGameCodec S ℓ Pt).Q.denote := (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  change ∀ v ∈ gsupp _ _ (wireEval _ (.cons s (.cons q' .nil))), _
  intro v hv'
  generalize hB : (AnsPred.inl A : AnsPred (prefixOpIface ℓ Pt MP w (hwPos hWin))) = B at hv'
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at hv'
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var (.succ .zero)) _ _ rfl,
    wireEval_caseSum] at hv'
  simp only [Expr.eval, Env.get] at hv'
  dsimp only [q'] at hv'
  rcases t with (kq | cq) | ⟨idx, sq⟩
  · have hqEq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    rw [hqEq] at hv'
    dsimp only [e2eTargetGameCodec] at hv'
    rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl,
      wireEval_caseSum] at hv'
    simp only [Expr.eval, Env.get] at hv'
    rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
      mem_gsupp_wireEval_bind_iff] at hv'
    obtain ⟨y, hy, hv''⟩ := hv'
    rw [mem_gsupp_wireEval_ret_iff] at hv''
    subst hv''
    subst hB
    simp only [Expr.eval, Env.get]
    exact hKi _ rfl y hy
  · cases cq with
    | startDR sid =>
      have hqEq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
      rw [hqEq] at hv'
      dsimp only [e2eTargetGameCodec] at hv'
      rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl,
        wireEval_caseSum] at hv'
      simp only [Expr.eval, Env.get] at hv'
      rw [lowerPrefixOpC_bind, lowerPrefixOpC_bind,
        lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl,
        mem_gsupp_wireEval_bind_iff] at hv'
      obtain ⟨yStart, hyStart, hv1⟩ := hv'
      rw [mem_gsupp_wireEval_bind_iff] at hv1
      obtain ⟨yProm, hyProm, hv2⟩ := hv1
      subst hB
      have hTightStart := hStart _ rfl yStart hyStart
      have hTightProm := hProm
        (.cons yStart
          (.cons (_root_.ReductionDsl.sidV (CryptoVerification.E2E.bhCtlUnStart (.startDR sid)))
            (.cons (Sum.inr (_root_.ReductionDsl.sidV (CryptoVerification.E2E.bhCtlUnStart (.startDR sid))))
              (.cons s (.cons (Sum.inl (Sum.inr (_root_.ReductionDsl.sidV
                (CryptoVerification.E2E.bhCtlUnStart (.startDR sid))))) .nil)))))
        hTightStart yProm hyProm
      rw [wireEval_caseSum] at hv2
      simp only [Expr.eval, Env.get] at hv2
      rcases yProm with p | p
      · dsimp only at hv2 hTightProm
        rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
          mem_gsupp_wireEval_ret_iff] at hv2
        subst hv2
        simp only [Expr.eval, Env.get]
        exact hTightProm
      · dsimp only at hv2 hTightProm
        rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
          mem_gsupp_wireEval_ret_iff] at hv2
        subst hv2
        simp only [Expr.eval, Env.get]
        exact hTightProm
  · have hqEq := e2eTargetGameCodecSat_qenc_inr S ℓ Pt w idx sq
    rw [hqEq] at hv'
    dsimp only [e2eTargetGameCodec] at hv'
    rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
      mem_gsupp_wireEval_bind_iff] at hv'
    obtain ⟨y, hy, hv''⟩ := hv'
    rw [mem_gsupp_wireEval_ret_iff] at hv''
    subst hv''
    subst hB
    simp only [Expr.eval, Env.get]
    exact hSm _ rfl y hy

/-- `GsTight` preservation across all 3 arms of lowered `rawPrefixRed.handlePre`. -/
private theorem gsTight_handlePre_lower {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (_h144 : 2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144)
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
      (prefixQTot b qStart qs - (m + 1))) s)
    (hSem : PrefixStateSem S ℓ b qStart (prefixQTot b qStart qs - (m + 1)) s)
    (hCan : PrefixCanonicalInv S ℓ b qStart s)
    (hTight : GsTight S ℓ (prefixQTot b qStart qs - (m + 1)) s) :
    ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (rawPrefixRed S ℓ MP qep b qStart (∑ i ∈ Finset.range qStart, qs i)
            (Finset.sup (Finset.range qStart) qs) k).handlePre)
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      match v with
      | .inl rs => GsTight S ℓ (prefixQTot b qStart qs - m) rs.2
      | .inr cp => GsTight S ℓ (prefixQTot b qStart qs + 1) cp.2.2 := by
  have hu : prefixQTot b qStart qs - (m + 1) ≤ 2 * prefixQTot b qStart qs + 2 := by omega
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let cKi0 := prefixKiStepHaltedC subs0 b_on
    (Γ := [_root_.ReductionDsl.keyIndQT S,
      (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cStart0 := localStartHaltedClampedC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart true
    (Γ := [sidT (ℓ := ℓ) (Pt := Pt) S,
      (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cProm0 := subs0.promoteSlotKC nInst
    (Γ := [(Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt),
      sidT (ℓ := ℓ) (Pt := Pt) S,
      (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q])
    (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0))
  let cSm0 := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart (Finset.sup (Finset.range qStart) qs) qep
    (Γ := stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0)
  have hPreEq :
      (rawPrefixRed S ℓ MP qep b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) k).handlePre =
      .caseSum .v1
        (.caseSum .v0
          (.bind cKi0 (.ret (.inl .v0)))
          (.bind cStart0
            (.bind cProm0
              (.caseSum .v0
                (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
                (.ret (.inr (.pair (.fst .v0)
                  (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))))
        (.bind cSm0 (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine gsupp_lowerPrefixOpC_forall_of_eq hPreEq.symm
    (fun res h => by rcases res with rs | cp <;> exact h)
    (gsTight_handlePre_lower_for hWin cKi0 cStart0 cProm0 cSm0 ?_ ?_ ?_ ?_)
  · refine psuppNF_post_mono
      (prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w (hwPos hWin) A
        (b := b) (qStart := qStart) (u := prefixQTot b qStart qs - (m + 1))
        (u' := prefixQTot b qStart qs - m) (by omega) b_on .v2 .v0 rfl
        (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
        (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact ⟨hSem, hCan.2.2, hCan.1⟩))
      ?_
    intro ρ' hρ' y hKi d hd gs hgs
    have hInstEq : y.2.1.2.2.2.1 = s.1.2.2.2.1 := by
      have h1 := hKi.1.1
      dsimp only [Expr.v2, Expr.eval] at h1
      rwa [hρ'] at h1
    rw [hInstEq] at hd
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hTight d hd gs hgs)
  · exact localStartHaltedClampedC_gsTight S ℓ w MP hWin hMPrim b_on qStart true
      (u := prefixQTot b qStart qs - (m + 1)) (u' := prefixQTot b qStart qs - m) (by omega)
      .v2 .v0 rfl rfl (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
      (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact hTight)
  · refine psuppNF_post_mono
      (promoteSlotKC_clamped_prefixSem S ℓ w (hwPos hWin) MP A qStart nInst
        (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)) rfl rfl rfl
        (P := fun (ρ' : Env [(Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt),
          sidT (ℓ := ℓ) (Pt := Pt) S,
          (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) =>
          GsTight S ℓ (prefixQTot b qStart qs - m) (ρ'.get .zero).2))
      ?_
    intro ρ' hTightStart yProm hPromPost
    rcases yProm with ⟨idx', d'⟩ | ⟨ctx', idx', d'⟩
    · intro inst hinst gs hgs
      have hInstEq := hPromPost.2.1
      dsimp only [Expr.v0, Expr.eval] at hInstEq
      rw [hInstEq] at hinst
      exact hTightStart inst hinst gs hgs
    · intro inst hinst gs hgs
      have hInstMem := hPromPost.2.2.2.2.2.2 inst hinst
      dsimp only [Expr.v0, Expr.eval] at hInstMem
      rcases hInstMem with hOld | hNone
      · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega))
          (hTightStart inst hOld gs hgs)
      · rw [hNone] at hgs; exact nomatch hgs
  · have hu' : prefixQTot b qStart qs - (m + 1) + 1 = prefixQTot b qStart qs - m := by omega
    refine psuppNF_mono
      (haltedStepLocalSmGenC_prefixReachShp_tight MP hWin H hMPrim hu
        (Γ' := [(e2eTargetGameCodec S ℓ Pt).Q]))
      (fun ρ' hρ' => by rw [hρ']; exact ⟨hShp, hSem, hCan.1, hTight⟩)
      (fun _ _ y hy => by rw [← hu']; exact hy.2)

/-- Opaque-arm walker for `GsTight` preservation across `rawPrefixRed.handlePost`. -/
private theorem gsTight_handlePost_lower_for {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    {uNext kClamped : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [_root_.ReductionDsl.keyIndQT S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)))
    (cStart : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      ((Ty.opt .nat).prod (PrefixExecSigmaTy S ℓ Pt)))
    (cExt : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [Ty.nat.prod (smQT (ℓ := ℓ) (Pt := Pt)),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (drvTy S ℓ Pt)))
    (cSm : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])
      (.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (PrefixExecSigmaTy S ℓ Pt)))
    (hKi : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => ρ.get (.succ (.succ .zero)) = s) cKi
      (fun _ y => GsTight S ℓ uNext y.2))
    (hStart : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => ρ.get (.succ (.succ .zero)) = s) cStart
      (fun _ yStart => GsTight S ℓ uNext yStart.2))
    (hExt : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => ρ.get (.succ .zero) = s) cExt
      (fun _ yExt => GsTight S ℓ uNext (yExt.2, s.2)))
    (hSm : PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun (ρ : Env (stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])) => ρ.get (.succ .zero) = s)
      cSm
      (fun _ y => GsTight S ℓ uNext y.2)) :
    ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (.caseSum .v1
            (.caseSum .v0
              cKi
              (.bind cStart (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
            (.ite (.eqN (.fst .v0) (.nat kClamped))
              (.bind cExt (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
              (.bind cSm (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))))
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      GsTight S ℓ uNext v.2 := by
  let q' : (e2eTargetGameCodec S ℓ Pt).Q.denote := (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  change ∀ v ∈ gsupp _ _ (wireEval _ (.cons s (.cons q' .nil))), _
  intro v hv'
  generalize hB : (AnsPred.inl A : AnsPred (prefixOpIface ℓ Pt MP w (hwPos hWin))) = B at hv'
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at hv'
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var (.succ .zero)) _ _ rfl,
    wireEval_caseSum] at hv'
  simp only [Expr.eval, Env.get] at hv'
  dsimp only [q'] at hv'
  rcases t with (kq | cq) | ⟨idx, sq⟩
  · have hqEq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    rw [hqEq] at hv'
    dsimp only [e2eTargetGameCodec] at hv'
    rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl,
      wireEval_caseSum] at hv'
    simp only [Expr.eval, Env.get] at hv'
    subst hB
    exact hKi _ rfl v hv'
  · cases cq with
    | startDR sid =>
      have hqEq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
      rw [hqEq] at hv'
      dsimp only [e2eTargetGameCodec] at hv'
      rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) (.var .zero) _ _ rfl,
        wireEval_caseSum] at hv'
      simp only [Expr.eval, Env.get] at hv'
      rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
        mem_gsupp_wireEval_bind_iff] at hv'
      obtain ⟨yStart, hyStart, hv''⟩ := hv'
      rw [mem_gsupp_wireEval_ret_iff] at hv''
      subst hv''
      subst hB
      simp only [Expr.eval, Env.get]
      exact hStart _ rfl yStart hyStart
  · have hqEq := e2eTargetGameCodecSat_qenc_inr S ℓ Pt w idx sq
    rw [hqEq] at hv'
    dsimp only [e2eTargetGameCodec] at hv'
    rw [lowerPrefixOpC_ite_of_qFree ℓ Pt MP w (hwPos hWin) _ _ _ rfl, wireEval_ite] at hv'
    simp only [Expr.eval, Env.get] at hv'
    split_ifs at hv' with heqK
    · rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
        mem_gsupp_wireEval_bind_iff] at hv'
      obtain ⟨yExt, hyExt, hv''⟩ := hv'
      rw [mem_gsupp_wireEval_ret_iff] at hv''
      subst hv''
      subst hB
      simp only [Expr.eval, Env.get]
      exact hExt _ rfl yExt hyExt
    · rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w (hwPos hWin) _ rfl,
        mem_gsupp_wireEval_bind_iff] at hv'
      obtain ⟨y, hy, hv''⟩ := hv'
      rw [mem_gsupp_wireEval_ret_iff] at hv''
      subst hv''
      subst hB
      simp only [Expr.eval, Env.get]
      exact hSm _ rfl y hy

/-- `GsTight` preservation across all 3 arms of lowered `rawPrefixRed.handlePost`. -/
private theorem gsTight_handlePost_lower {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (_h144 : 2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144)
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n)
      (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)))) s)
    (hSem : PrefixStateSem S ℓ b qStart
      (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1))) s)
    (hCan : PrefixCanonicalInv S ℓ b qStart s)
    (hTight : GsTight S ℓ (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1))) s) :
    ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (rawPrefixRed S ℓ MP qep b qStart (∑ i ∈ Finset.range qStart, qs i)
            (Finset.sup (Finset.range qStart) qs) k).handlePost)
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      GsTight S ℓ (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) v.2 := by
  have hu : prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)) ≤
      2 * prefixQTot b qStart qs + 2 := by omega
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let cKi0 := prefixKiStepHaltedC subs0 b_on
    (Γ := [_root_.ReductionDsl.keyIndQT S,
      (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cStart0 := localStartHaltedClampedC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
    (Γ := [sidT (ℓ := ℓ) (Pt := Pt) S,
      (_root_.ReductionDsl.keyIndQT S).sum (sidT (ℓ := ℓ) (Pt := Pt) S),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) .v2 .v0
  let cExt0 := extSmStepHaltedC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst
    (Γ := [Ty.nat.prod (smQT (ℓ := ℓ) (Pt := Pt)),
      PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q])
    (.nat (min k nInst)) (.fst .v1) (.snd .v0)
  let cSm0 := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart (Finset.sup (Finset.range qStart) qs) qep
    (Γ := stepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0)
  have hPostEq :
      (rawPrefixRed S ℓ MP qep b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) k).handlePost =
      .caseSum .v1
        (.caseSum .v0
          cKi0
          (.bind cStart0 (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
        (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
          (.bind cExt0 (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
          (.bind cSm0 (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine gsupp_lowerPrefixOpC_forall_of_eq hPostEq.symm (fun _ h => h)
    (gsTight_handlePost_lower_for hWin (kClamped := min k nInst) cKi0 cStart0 cExt0 cSm0 ?_ ?_ ?_ ?_)
  · refine psuppNF_post_mono
      (prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w (hwPos hWin) A
        (b := b) (qStart := qStart)
        (u := prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)))
        (u' := prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) (by omega)
        b_on .v2 .v0 rfl
        (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
        (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact ⟨hSem, hCan.2.2, hCan.1⟩))
      ?_
    intro ρ' hρ' y hKi d hd gs hgs
    have hInstEq : y.2.1.2.2.2.1 = s.1.2.2.2.1 := by
      have h1 := hKi.1.1
      dsimp only [Expr.v2, Expr.eval] at h1
      rwa [hρ'] at h1
    rw [hInstEq] at hd
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hTight d hd gs hgs)
  · exact localStartHaltedClampedC_gsTight S ℓ w MP hWin hMPrim b_on qStart false
      (u := prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)))
      (u' := prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) (by omega)
      .v2 .v0 rfl rfl (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
      (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact hTight)
  · refine psuppNF_post_mono
      (extSmStepHaltedC_drvPost A b_on nInst (.nat (min k nInst))
        (.fst .v1) (.snd .v0) rfl rfl rfl
        (P := fun ρ' => ρ'.get (.succ .zero) = s))
      ?_
    intro ρ' hρ' yExt hExt d hd gs hgs
    have hInstEq : yExt.2.2.2.2.1 = s.1.2.2.2.1 := by
      have h1 := hExt.2.2.2.1
      dsimp only [Expr.v1, Expr.eval] at h1
      rwa [hρ'] at h1
    rw [hInstEq] at hd
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hTight d hd gs hgs)
  · have hu' : prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)) + 1 =
        prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m) := by omega
    refine psuppNF_mono
      (haltedStepLocalSmGenC_prefixReachShp_tight MP hWin H hMPrim hu
        (Γ' := [(e2eTargetGameCodec S ℓ Pt).Q]))
      (fun ρ' hρ' => by rw [hρ']; exact ⟨hShp, hSem, hCan.1, hTight⟩)
      (fun _ _ y hy => by rw [← hu']; exact hy.2)

/-- **5-conjunct `t`-indexed tight `reach_ok` obligation** (`For`-style over opaque phase
computations, matching `GuardedPrefixReachOKFor`). -/
@[expose] def GuardedPrefixReachTightOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let R1 := PrefixReach1Tight S ℓ nIO b qStart qTot k (Pt := Pt)
  let RP := PrefixReachPTight S ℓ nIO b qStart qTot (Pt := Pt)
  let R2 := PrefixReach2Tight S ℓ nIO b qStart qTot (Pt := Pt)
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), R1 qTot v.2) ∧
  (∀ m s, m < qTot → R1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => R1 m u.2) (fun u => RP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → R1 m s → R2 qTot s) ∧
  (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → RP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), R2 qTot v.2) ∧
  (∀ m s, m < qTot → R2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), R2 m v.2)

/-- **5-conjunct `∃ t`-packaged tight `reach_ok` obligation** (`For`-style over opaque phase
computations, matching `GuardedPrefixReachOKExFor`). -/
@[expose] def GuardedPrefixReachTightOKExFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))))
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let R1 := PrefixReach1Tight S ℓ nIO b qStart qTot k (Pt := Pt)
  let RPEx := PrefixReachPTightEx S ℓ nIO b qStart qTot (Pt := Pt)
  let R2 := PrefixReach2Tight S ℓ nIO b qStart qTot (Pt := Pt)
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), R1 qTot v.2) ∧
  (∀ m s, m < qTot → R1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => R1 m u.2) (fun u => RPEx u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → R1 m s → R2 qTot s) ∧
  (∀ pv s, RPEx pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), R2 qTot v.2) ∧
  (∀ m s, m < qTot → R2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), R2 m v.2)

/-- Concrete `t`-indexed `GuardedPrefixReachTightOK` on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixReachTightOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  GuardedPrefixReachTightOKFor S ℓ MP w nIO hw0 A b qStart k qTot
    Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost

/-- Concrete `∃ t`-packaged `GuardedPrefixReachTightOKEx` on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixReachTightOKEx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  GuardedPrefixReachTightOKExFor S ℓ MP w nIO hw0 A b qStart k qTot
    Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost

private theorem prefixReachTight_reach_ok_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart k qTot : ℕ)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    {cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cPreRaw : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))))}
    {cPostRaw : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hInitInv : PrefixInitInvOKFor S ℓ MP w nIO hw0 b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) cInit)
    (hInitEq : PrefixInitEqFor S ℓ MP w hw0 cInit)
    (hResInv : PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) cRes)
    (hResExInv : PrefixResumeInvExOKFor S ℓ MP w nIO hw0 b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) cRes)
    (hResEq : PrefixResumeEqFor S ℓ MP w hw0 cRes)
    (hPreSem : GuardedPreOnlySemFor S ℓ MP w nIO hw0 A b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) cPre)
    (hPostSem : GuardedPostOnlySemFor S ℓ MP w nIO hw0 A b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) cPost)
    (hPreGuard : ∀ s t {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval cPre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cPreRaw)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧ v = .inl (.inl (.inl (.inl ())), s)))
    (hPostGuard : ∀ s t {v},
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      (Bundle32OkProp t ∧
        v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cPostRaw)
            (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) ∨
      (¬ Bundle32OkProp t ∧ v = (.inl (.inl (.inl ())), s)))
    (hPreShp : ∀ m s t, m < qTot →
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot - (m + 1))) s →
      PrefixStateSem S ℓ b qStart (qTot - (m + 1)) s →
      PrefixCanonicalInv S ℓ b qStart s →
      GsTight S ℓ (qTot - (m + 1)) s →
      (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cPreRaw)
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        match v with
        | .inl rs => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot - m)) rs.2 ∧
            GsTight S ℓ (qTot - m) rs.2
        | .inr cp => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1)) cp.2.2 ∧
            GsTight S ℓ (qTot + 1) cp.2.2)
    (hPostShp : ∀ m s t, m < qTot →
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1 + (qTot - (m + 1)))) s →
      PrefixStateSem S ℓ b qStart (qTot + 1 + (qTot - (m + 1))) s →
      PrefixCanonicalInv S ℓ b qStart s →
      GsTight S ℓ (qTot + 1 + (qTot - (m + 1))) s →
      (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cPostRaw)
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1 + (qTot - m))) v.2 ∧
          GsTight S ℓ (qTot + 1 + (qTot - m)) v.2) :
    GuardedPrefixReachTightOKFor S ℓ MP w nIO hw0 A b qStart k qTot cInit cPre cRes cPost ∧
      GuardedPrefixReachTightOKExFor S ℓ MP w nIO hw0 A b qStart k qTot cInit cPre cRes cPost := by
  have hInit : ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cInit (.cons () .nil)),
      PrefixReach1Tight S ℓ nIO b qStart qTot k qTot v.2 := by
    intro v hv
    refine ⟨hInitInv A v hv, ?_⟩
    rw [hInitEq A v hv]
    intro d hd; exact nomatch hd
  have hPre : ∀ m s, m < qTot → PrefixReach1Tight S ℓ nIO b qStart qTot k (m + 1) s →
      ∀ t, (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval cPre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        Sum.elim (fun u => PrefixReach1Tight S ℓ nIO b qStart qTot k m u.2)
          (fun u => PrefixReachPTight S ℓ nIO b qStart qTot t u.2.1 u.2.2) v := by
    intro m s hm ⟨hR1, hTight⟩ t ht v hv
    have hSemOut := hPreSem m s t hm hR1 ht v hv
    rcases hPreGuard s t hv with ⟨_, hv'⟩ | ⟨_, hEq⟩
    · obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR1.1
      have hOut := hPreShp m s t hm hShp hSem.2 hR1.2.1 hTight ht v hv'
      rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
      · exact ⟨⟨(prefixReach1_iff S ℓ nIO b qStart qTot m s').2 ⟨hOut.1, hSemOut.1⟩,
            hSemOut.2.1, hSemOut.2.2⟩, hOut.2⟩
      · exact ⟨⟨(prefixReachP_iff S ℓ nIO b qStart qTot t pv s').2
            ⟨⟨by
                cases pv with
                | none => trivial
                | some i0 =>
                    have hlt := hSemOut.1.2.1 i0 rfl
                    have hle : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤ qStart :=
                      min_le_left _ _
                    change i0 ≤ qStart + 1
                    exact Nat.le_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hle)),
              hOut.1⟩,
            hSemOut.1⟩, hSemOut.2⟩, hOut.2⟩
    · subst hEq
      have hShp1 := ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR1.1).1
      exact ⟨⟨(prefixReach1_iff S ℓ nIO b qStart qTot m s).2
          ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (by omega)) hShp1, hSemOut.1⟩,
        hSemOut.2.1, hSemOut.2.2⟩, gsTight_mono (by omega) hTight⟩
  have hCh : ∀ m (s : (PrefixExecSigmaTy S ℓ Pt).denote), m ≤ qTot →
      PrefixReach1Tight S ℓ nIO b qStart qTot k m s →
      PrefixReach2Tight S ℓ nIO b qStart qTot qTot s := by
    intro m s hm ⟨hR1, hTight⟩
    exact ⟨chDone_closed_reach1_to_reach2 hm hR1, gsTight_mono (by omega) hTight⟩
  have hRes : ∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO →
      PrefixReachPTight S ℓ nIO b qStart qTot t pv s → ∀ y : Bool,
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))),
        PrefixReach2Tight S ℓ nIO b qStart qTot qTot v.2 := by
    intro t pv s _ _ ⟨hRP, hTight⟩ y v hv
    refine ⟨(hResInv A t pv s y hRP v hv).1, ?_⟩
    have hInstEq : v.2.1.2.2.2.1 = s.1.2.2.2.1 := by rw [hResEq A s pv y v hv]; rfl
    intro d hd gs hgs; rw [hInstEq] at hd
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hTight d hd gs hgs)
  have hResEx : ∀ pv s, PrefixReachPTightEx S ℓ nIO b qStart qTot pv s → ∀ y : Bool,
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))),
        PrefixReach2Tight S ℓ nIO b qStart qTot qTot v.2 := by
    intro pv s ⟨hRPEx, hTight⟩ y v hv
    refine ⟨(hResExInv A pv s y hRPEx v hv).1, ?_⟩
    have hInstEq : v.2.1.2.2.2.1 = s.1.2.2.2.1 := by rw [hResEq A s pv y v hv]; rfl
    intro d hd gs hgs; rw [hInstEq] at hd
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hTight d hd gs hgs)
  have hPost : ∀ m s, m < qTot → PrefixReach2Tight S ℓ nIO b qStart qTot (m + 1) s →
      ∀ t, (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        PrefixReach2Tight S ℓ nIO b qStart qTot m v.2 := by
    intro m s hm ⟨hR2, hTight⟩ t ht v hv
    have hSemOut := hPostSem m s t hm hR2 ht v hv
    rcases hPostGuard s t hv with ⟨_, hv'⟩ | ⟨_, hEq⟩
    · obtain ⟨hShp, hSem⟩ := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2.1
      have hOut := hPostShp m s t hm hShp hSem.2 hR2.2 hTight ht v hv'
      exact ⟨⟨(prefixReach2_iff S ℓ nIO b qStart qTot m v.2).2 ⟨hOut.1, hSemOut.1⟩, hSemOut.2⟩,
        hOut.2⟩
    · subst hEq
      have hShp2 := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2.1).1
      exact ⟨⟨(prefixReach2_iff S ℓ nIO b qStart qTot m s).2
          ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (by omega)) hShp2, hSemOut.1⟩,
        hSemOut.2⟩, gsTight_mono (by omega) hTight⟩
  refine ⟨⟨hInit, hPre, hCh, hRes, hPost⟩, ⟨hInit, fun m s hm h1 t ht v hv => ?_, hCh, hResEx, hPost⟩⟩
  have hvOut := hPre m s hm h1 t ht v hv
  rcases v with u | u
  · exact hvOut
  · exact ⟨⟨⟨t, hvOut.1.1⟩, hvOut.1.2⟩, hvOut.2⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional (ZERO-`h8Q`) 5-conjunct `reach_ok` (both `t`-indexed AND `∃ t`-packaged) on
`Rp' := haltedPurePrefixRed2Guarded`** across all `64 ≤ w ≤ 192`. -/
theorem prefixReachTight_reach_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n capS : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    GuardedPrefixReachTightOK S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot ∧
      GuardedPrefixReachTightOKEx S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot := by
  intro nIO qDR qInst qTot
  have H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  have hMPrim := mprimGuardOn_of_le_prefixLiftAnsPred hA
  have h144 := two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  have hqStart := qStart_le_two_pow_32_add_prefixQTot_succ b qStart qs
  exact prefixReachTight_reach_ok_for S ℓ MP w nIO (hwPos hWin) A b qStart k qTot
    (cPreRaw := (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePre)
    (cPostRaw := (rawPrefixRed S ℓ MP qep b qStart qDR qInst k).handlePost)
    (guarded_init_reach1_with_inv S ℓ MP qep w nIO (hwPos hWin) b qStart qDR qInst k qTot
      (emptyPrefixState_canonicalInv S ℓ b qStart Pt)
      (emptyPrefixState_canonicalPreInv S ℓ b qStart k Pt))
    (guarded_init_gsupp_eq_empty S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP qep w nIO (hwPos hWin)
      b qStart qDR qInst k qTot hqStart (drvFlipPres_canonicalInv S ℓ b qStart))
    (guarded_resume_reach2_and_ansPost_with_inv_ex S ℓ MP qep w nIO (hwPos hWin)
      b qStart qDR qInst k qTot hqStart (drvFlipPres_canonicalInv S ℓ b qStart))
    (guarded_resume_gsupp_eq_flip S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (guardedPreOnlySem_closed S ℓ MP qep w nIO hWin hMPrim b qStart qDR qInst k qTot (by omega))
    (guardedPostOnlySem_closed S ℓ MP qep w nIO hWin hMPrim b qStart qDR qInst k qTot h144)
    (guardPre_mem_gsupp_lower S ℓ MP qep w (hwPos hWin) A b qStart qDR qInst k)
    (guardPost_mem_gsupp_lower S ℓ MP qep w (hwPos hWin) A b qStart qDR qInst k)
    (fun m s t hm hShp hSem hCan hTight ht v hv' => by
      have hu : qTot - (m + 1) ≤ 2 * qTot + 2 := by omega
      have hStep := sat_handlePre_step (k := k) MP hS hWin H hcap8ℓ hcapFit hA hm hShp hSem hCan.1 ht rfl
        (fun pv hpv hEnv =>
          haltedStepLocalSmGenC_prefix_compFitsW_tight MP hWin H hℓ hMPrim hu
            (Γ' := [(e2eTargetGameCodecSat S ℓ Pt w).Q])
            (.cons pv (.cons s (.cons (Sum.inr pv) .nil)) :
              Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
            hEnv hShp hSem hCan.1 hTight ⟨t, ht, hpv⟩)
        (fun pv _ =>
          drReach_tight_step_shp MP hWin H hMPrim hu (by omega)
            (.cons pv (.cons s (.cons (Sum.inr pv) .nil)) :
              Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
            hShp hSem hCan.1 hTight)
      have hShpOut := hStep.2 v hv'
      have hGsOut := gsTight_handlePre_lower (k := k) MP hWin H hMPrim h144 hm
        hShp hSem hCan hTight v hv'
      rcases v with rs | cp
      · exact ⟨hShpOut, hGsOut⟩
      · exact ⟨hShpOut, hGsOut⟩)
    (fun m s t hm hShp hSem hCan hTight ht v hv' => by
      have hu : qTot + 1 + (qTot - (m + 1)) ≤ 2 * qTot + 2 := by omega
      have hStep := sat_handlePost_step (k := k) MP hS hWin H hcap8ℓ hcapFit hA hm hShp hSem hCan.1 ht rfl
        (fun pv hpv hEnv =>
          haltedStepLocalSmGenC_prefix_compFitsW_tight MP hWin H hℓ hMPrim hu
            (Γ' := [(e2eTargetGameCodecSat S ℓ Pt w).Q])
            (.cons pv (.cons s (.cons (Sum.inr pv) .nil)) :
              Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
            hEnv hShp hSem hCan.1 hTight ⟨t, ht, hpv⟩)
        (fun pv _ =>
          drReach_tight_step_shp MP hWin H hMPrim hu (by omega)
            (.cons pv (.cons s (.cons (Sum.inr pv) .nil)) :
              Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
            hShp hSem hCan.1 hTight)
      exact ⟨hStep.2 v hv',
        gsTight_handlePost_lower (k := k) MP hWin H hMPrim h144 hm hShp hSem hCan hTight v hv'⟩)

set_option maxHeartbeats 1600000 in
/-- **Unconditional (ZERO-`h8Q`) 6-phase `compFitsW` on unguarded `Rp := haltedPurePrefixRed2Sat`**
across all `64 ≤ w ≤ 192`. -/
theorem haltedPurePrefixRed2Sat_phases_compFitsW_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n capS : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := prefixQTot b qStart qs
    HaltedPurePrefixRed2SatPhasesCompFitsW S ℓ MP qep w nIO (hwPos hWin) A
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot) := by
  have H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  have hMPrim := mprimGuardOn_of_le_prefixLiftAnsPred hA
  obtain ⟨hInit, hCh, hRes, hFin⟩ := sat_pure4_compFitsW (k := k) MP hS hWin H hcap8ℓ hcapFit hA
  refine haltedPurePrefixRed2Sat_phases_of_lower S ℓ MP qep w (sessionIOBound ℓ qep n) (hwPos hWin) A
    b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
    (prefixQTot b qStart qs) hInit (fun m t s ht hm ⟨hR1, hTight⟩ => ?_)
    (fun m s bOut hm ⟨hR1, _⟩ => hCh m s bOut hm hR1.1)
    (fun pv s y ⟨hRP, _⟩ => hRes pv s y hRP.1)
    (fun m t s ht hm ⟨hR2, hTight⟩ => ?_)
    (fun m s bOut y hm ⟨hR2, _⟩ => hFin m s bOut y hm hR2.1)
  · obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ (sessionIOBound ℓ qep n) b qStart _ (m + 1) s).1 hR1.1
    have hu : prefixQTot b qStart qs - (m + 1) ≤ 2 * prefixQTot b qStart qs + 2 := by omega
    exact (sat_handlePre_step (k := k) MP hS hWin H hcap8ℓ hcapFit hA hm hShp hSem.2 hR1.2.1.1 ht rfl
      (fun v hv hEnv =>
        haltedStepLocalSmGenC_prefix_compFitsW_tight MP hWin H hℓ hMPrim hu
          (Γ' := [(e2eTargetGameCodecSat S ℓ Pt w).Q])
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
          hEnv hShp hSem.2 hR1.2.1.1 hTight ⟨t, ht, hv⟩)
      (fun v _ =>
        drReach_tight_step_shp MP hWin H hMPrim hu (by omega)
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
          hShp hSem.2 hR1.2.1.1 hTight)).1
  · obtain ⟨hShp, hSem⟩ := (prefixReach2_iff S ℓ (sessionIOBound ℓ qep n) b qStart _ (m + 1) s).1 hR2.1
    have hu : prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - (m + 1)) ≤
        2 * prefixQTot b qStart qs + 2 := by omega
    exact (sat_handlePost_step (k := k) MP hS hWin H hcap8ℓ hcapFit hA hm hShp hSem.2 hR2.2.1 ht rfl
      (fun v hv hEnv =>
        haltedStepLocalSmGenC_prefix_compFitsW_tight MP hWin H hℓ hMPrim hu
          (Γ' := [(e2eTargetGameCodecSat S ℓ Pt w).Q])
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
          hEnv hShp hSem.2 hR2.2.1 hTight ⟨t, ht, hv⟩)
      (fun v _ =>
        drReach_tight_step_shp MP hWin H hMPrim hu (by omega)
          (.cons v (.cons s (.cons (Sum.inr v) .nil)) :
            Env (stepCtx S ℓ Pt [(e2eTargetGameCodecSat S ℓ Pt w).Q]))
          hShp hSem.2 hR2.2.1 hTight)).1

/-- **Unconditional (ZERO-`h8Q`) 6-phase `compFitsW` on guarded `Rp' := haltedPurePrefixRed2Guarded`**
across all `64 ≤ w ≤ 192`. -/
theorem haltedPurePrefixRed2Guarded_phases_compFitsW_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n capS : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := prefixQTot b qStart qs
    HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w nIO (hwPos hWin) A
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot) :=
  guarded_phases_compFitsW_of_sat MP hS hWin
    (prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW)
    (haltedPurePrefixRed2Sat_phases_compFitsW_tight S ℓ MP qep w n capS hS hWin b qStart qs k
      hPtW hW hℓ hcap8ℓ hcapFit hA)

/-- Unconditional tight 6-phase `compFitsW` on `Rp'` at `prefixLiftAnsPred` (`capS = sessionIOBound ℓ qep n`). -/
theorem tight_bundle_nIO {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    let A := prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO
    HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w nIO (hwPos hWin) A
      b qStart qDR qInst k qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot) := by
  have H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  exact haltedPurePrefixRed2Guarded_phases_compFitsW_tight S ℓ MP qep w n (sessionIOBound ℓ qep n)
    hS hWin b qStart qs k hPtW hW hℓ H.cap8ℓ H.hnIO_fit (fun _ _ _ _ h => h)

/-- Unconditional tight 6-phase `compFitsW` on `Rp'` at `qcs.A`
(`qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr`). -/
theorem tight_bundle_qcs {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w nIO (hwPos hWin) qcs.A
      b qStart qDR qInst k qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot) :=
  tight_bundle_nIO S ℓ MP qep w n hS hWin b qStart qs k hPtW hW hℓ

end TightAPI

/-! ## §6. Closed Zero-Binder `X25519Pt` Regime A & Regime B Witnesses (NO `ramWireMax`) -/

section RegimeWitnesses

end RegimeWitnesses

end ClosePart

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
