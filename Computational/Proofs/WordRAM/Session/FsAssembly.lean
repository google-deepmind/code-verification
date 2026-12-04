/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompilePad  -- proof-setup: allow-public-import statements mention padIface/padWireSurj/fsCover/coinWireBij
public import Computational.Proofs.WordRAM.Session.FsWireSurj  -- proof-setup: allow-public-import statements mention fsaeadPubWireBij/slotOtccaWireBij/saltPrfWireBij/wireOtccaSurj
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound  -- proof-setup: allow-public-import statements mention FsCostedReds/evalTwoStage1
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.ReductionDsl.OpQueryRest

/-!
# Word-RAM Session FS family assembly (`FsRAMRedsOK` and `FsMaps` agreement, SC2)

Untrusted, proofs only. Instantiates `OpQueryPad` (`fsCover`) and `LiftCompilePad` on all nine
reductions of an `FsCostedReds` bundle (`pubRed`, `prgRedZero`, `multiRed`, `slotSaltRed`,
`lSaltRed`, `slotWireRed`, `lWireRed`, `prgRedAuth`, `multiRedAuth`):

* `FsCompileCode` / `compileFsRAMReds`: lifts each field with `fsTbl` + `padRestL`/`padRestC` and
  compiles via `compileRedB` (five single-stage fields) or `compileRed2B` (four two-stage hybrids).
* Unconditionally discharged obligations (NOT carried in `FsCompileOK` / `FsCompileSim`):
  - **Base wire bijections/surjections** (`FsWireSurj`): `fsaeadPubWireBij` (`pubRed`),
    `slotOtccaWireBij` (`multiRed`, `multiRedAuth`, `slotSaltRed`, `slotWireRed`),
    `saltPrfWireBij` (`lSaltRed`), `coinWireBij` (`prgRedZero`, `prgRedAuth`), and
    `wireOtccaSurj` (`lWireRed` — **no** vacuous `WireBij` is assumed on `wireOtccaTargetIface`,
    where `fitBytesN 66` on unbounded `Bytes` is non-injective; `wireOtccaSurj_ofQ_toQ` +
    `lIds_toList_length` establish `ofQ ∘ toQ = id` on the 66-byte `lIds` queries `lWireRed`
    actually issues).
  - **Challenger `LawfulBitCodec` and `CanonBitCodec` laws** (`SessionCodecsLawful`, from
    `hPt : LawfulBitCodec Pt`).
  - **Verbatim coin forwarding** (`*_fwdU`) and **primitive answerer `AnsOK`**
    (`ansOK_fsTbl_simAdv`, `ansOK_fsTbl_simCoin`).
* Named remaining compiler obligations:
  - `FsCompileOK` → **`fsRAMRedsOK_compile`** (`FsRAMRedsOK`, plus `fsRAMRedsOK_compile_session` at
    `fsQ q` and `qep + 1`).
  - `FsCompileSim` → **`fsToMaps_agree`** (`FsMapsAgree` between `(compileFsRAMReds …).toMaps` and
    `fsDslMaps`, plus `fsToMaps_agree_session` at `fsQ q` and `qep + 1`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMSnapshot GameWireCodec
  RAMHandleChainHaltsWithin RAMStage1ChainHaltsWithin OracleRAMTransducer TwoStageRAMTransducer)
open _root_.MainSecurity.RAMBound (ramBudget ramTime ramBudget2)
open _root_.ReductionDsl (Ty Iface GameCodec CostedReduction TwoStageCostedReduction atomicSig
  atomicFsOps BV256 coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec slotOtccaCodec)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsSlotCount FsCostedReds evalTwoStage1)
open _root_.CryptoVerification.E2E (FsPubAdv SlotAdv FsMaps ratchetFsAdapterBudgetN
  fsRatchetCostBudgetN)
open _root_.CryptoVerification.E2E.RAM (SessPrimArgs FsG FsPubG SlotG SaltPrfG WireG FsRAMReds
  FsRAMRedsOK gameOf fsQ advWire advWire2 coinWire2 advCls advDflt coinCls coinDflt AdvRedOK
  AdvRed2OK CoinRed2OK runAdv runAdv2 runCoin2 lawful_saltPrfG_domain lawful_saltPrfG_sigma
  lawful_wireG_domain lawful_wireG_sigma lawful_fsPubG_domain lawful_fsPubG_sigma
  lawful_slotG_domain lawful_slotG_sigma)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftRed liftRed2 WireBij inlRed2_totalCost
  inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl fsTbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov fsCover padRestL padIface coinEmb
  primEmbR padRestC padCoinIface coinWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimDomain
  canon_sessPrimSigma lawful_primAdd_domain canon_primAdd_sigma)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (padWireSurj 
 runCoin2_coinCompile2B
 ansOK_fsTbl_simAdv ansOK_fsTbl_simCoin)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij
  fsaeadPubWireBij wireOtccaSurj saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU
  fsaeadPubTargetIface_fwdU wireOtccaTargetIface_fwdU coinOnlyBaseIface_fwdU)

namespace Computational.Proofs.WordRAM.Session.FsAssembly

/-! ## 1. Padded FS interfaces, wire surjections, and code bundles -/

section Defs

variable (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)

/-- `fsTbl` through the middle assumption-target embedding `TEmbed.primL`. -/
abbrev fsTblAdv {ιW : Type} (W : OracleSpec ιW) :=
  fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT

/-- `fsCover` through `TEmbed.primL`. -/
abbrev fsCovAdv {ιW : Type} (W : OracleSpec ιW) :=
  fsCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT

/-- Padded lifted interface for an FS assumption-target reduction over `I`. -/
abbrev fsPadIface {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  padIface ℓ Pt W (fsCovAdv ℓ Pt C encT W) I

/-- Padded wire surjection for an FS assumption-target reduction over `I`. -/
@[expose] def fsPadSurj {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hI : WireSurj W I) :
    WireSurj (sessPrimSpec ℓ Pt + W) (fsPadIface ℓ Pt C encT W I) :=
  padWireSurj ℓ Pt W (fsCovAdv ℓ Pt C encT W) I hI

/-- Padded single-stage lift of an FS assumption-target reduction. -/
@[expose, reducible] def fsLiftRest1 {ιW κ : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool) :=
  liftRestRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I)
    (padRestL ℓ Pt W fsCov) R

/-- Padded two-stage lift of an FS assumption-target reduction. -/
@[expose, reducible] def fsLiftRest2 {ιW κ : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .unit .unit .bool) :=
  liftRestRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I)
    (padRestL ℓ Pt W fsCov) R

/-- `fsTbl` through `primEmbR` for coin-target FS reductions. -/
abbrev fsTblCoin := fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT

/-- `fsCover` through `primEmbR` for coin-target FS reductions. -/
abbrev fsCovCoin := fsCover ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT

/-- Padded coin-target interface over `coinOnlyBaseIface`. -/
abbrev fsCoinPadIface := padCoinIface ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)

/-- Wire bijection of `fsCoinPadIface` onto `sessPrimSpec ℓ Pt`. -/
@[expose] def fsCoinBij : WireBij (sessPrimSpec ℓ Pt) (fsCoinPadIface ℓ Pt C encT) :=
  coinWireBij ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)

/-- Padded two-stage lift of a coin-target FS reduction over `coinOnlyBaseIface`. -/
@[expose, reducible] def fsLiftCoin2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd rIn aIn
      .bool .unit .unit .bool) :=
  liftRestRed2 (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIface ℓ Pt)) (padRestC ℓ Pt fsCov) R

/-- Compiler hole-code witness for a single-stage FS assumption-target reduction. -/
structure FsAdv1Code {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
  rc : RedCode

/-- Compile a single-stage FS assumption-target reduction with `cd` at word width `w`. -/
@[expose] def FsAdv1Code.compile {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsAdv1Code ℓ Pt C encT W I) (w : Nat)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool) :
    OracleRAMTransducer :=
  compileRedB cd.B w cd.E cd.EC (fsLiftRest1 ℓ Pt C encT W I R) cd.rc

/-- Compiler hole-code witness for a two-stage FS assumption-target reduction. -/
structure FsAdv2Code {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I)
  rc : RedCode2

/-- Compile a two-stage FS assumption-target reduction with `cd` at word width `w`. -/
@[expose] def FsAdv2Code.compile {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsAdv2Code ℓ Pt C encT W I) (w : Nat)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .unit .unit .bool) :
    TwoStageRAMTransducer :=
  compileRed2B cd.B w cd.E cd.EC (fsLiftRest2 ℓ Pt C encT W I R) cd.rc

/-- Compiler hole-code witness for a two-stage FS coin-target reduction (`prgRedZero`/`prgRedAuth`). -/
structure FsCoin2Code where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsCoinPadIface ℓ Pt C encT)
  rc : RedCode2

/-- Compile a two-stage FS coin-target reduction with `cd` at word width `w`. -/
@[expose] def FsCoin2Code.compile {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsCoin2Code ℓ Pt C encT) (w : Nat)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd rIn aIn
      .bool .unit .unit .bool) :
    TwoStageRAMTransducer :=
  compileRed2B cd.B w cd.E cd.EC (fsLiftCoin2 ℓ Pt C encT R) cd.rc

/-- Compiler hole-code bundle for all nine fields of `FsCostedReds`. -/
structure FsCompileCode where
  pubRed : FsAdv1Code ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIface ℓ Pt)
  prgRedZero : ℕ → FsCoin2Code ℓ Pt C encT
  multiRed : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt)
  slotSaltRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt)
  lSaltRed : FsAdv1Code ℓ Pt C encT SaltPrfG (saltPrfTargetIface ℓ Pt)
  slotWireRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt)
  lWireRed : FsAdv1Code ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIface ℓ Pt)
  prgRedAuth : ℕ → FsCoin2Code ℓ Pt C encT
  multiRedAuth : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt)

end Defs

/-! ## 2. Resource bounds (`FsRAMRedsOK`) -/

section Bounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  {C : Crypto} {encT : Pt → PublicKey}

/-- Per-field resource-bound obligations for a single-stage FS assumption-target reduction
(wire surjection and challenger codec laws are supplied unconditionally at call sites). -/
structure FsAdv1OK {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsAdv1Code ℓ Pt C encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB35 : cd.B ≤ 35
  hD : (cd.compile ℓ Pt C encT w R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : Nat, 35 + cX ≤ 1024 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + qF * phaseOverhead cd.rc.step + phaseOverhead cd.rc.fin ≤
      cX * cc + cW * (qF + 1) * (n + 1) + c0
  hcost : (liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W)
    (noStbl I) R).totalCost qF ≤ cc
  hS : (cd.compile ℓ Pt C encT w R).tStep ≤ ramTime cc qF n
  hCh : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I)))
    (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF n (ramBudget w n (ramTime cc qF n)).space

/-- Per-field resource-bound obligations for a two-stage FS assumption-target reduction. -/
structure FsAdv2OK {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsAdv2Code ℓ Pt C encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT w R).descBits ≤ (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT w R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT w R).tPost ≤ ramTime cc qF n
  hcost : (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W)
    (noStbl I) R).totalCost qF ≤ cc
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    ((advWire2 ℓ Pt W g () ()).withBridges
      (wireBridgeT (fsPadIface ℓ Pt C encT W I)) (wireBridgeT (fsPadIface ℓ Pt C encT W I)))
    (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF qF n
    (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

/-- Per-field resource-bound obligations for a two-stage FS coin-target reduction (`prgRedZero`,
`prgRedAuth`), holding uniformly across PRG challenges `rc : BitVec 256 × BitVec 256`. -/
structure FsCoin2OK {κ : Type} {G : OracleSpec κ} (g : GameWireCodec G)
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsCoin2Code ℓ Pt C encT)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT w R).descBits ≤ (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT w R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT w R).tPost ≤ ramTime cc qF n
  hcost : (liftRed2 (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIface ℓ Pt)) R).totalCost qF ≤ cc
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : ∀ rc : BitVec 256 × BitVec 256,
    @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fsCoinBij ℓ Pt C encT).domCodec (fsCoinBij ℓ Pt C encT).pairCodec
      (fsCoinBij ℓ Pt C encT).domCodec (fsCoinBij ℓ Pt C encT).pairCodec
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIface ℓ Pt C encT)) (wireBridgeT (fsCoinPadIface ℓ Pt C encT)))
      (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF qF n
      (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

/-- **Remaining resource-bound obligations for `FsRAMRedsOK`** on a compiled `FsCostedReds` bundle:
no `WireBij` or `WireSurj` hypotheses (all four base target interfaces are discharged in
`FsWireSurj`, with `wireOtccaSurj` used on `lWireRed`), and no codec-law hypotheses. -/
structure FsCompileOK {idOf : Party → IdentityKey} (w n qR qep : Nat)
    (cd : FsCompileCode ℓ Pt C encT) (R : FsCostedReds C protoSignalCodec ℓ encT idOf) : Prop where
  pubRed : FsAdv1OK (fsaeadPubWireBij ℓ Pt).toSurj (gameOf (FsG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.pubRed R.pubRed
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2OK (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j)) (R.prgRedZero (slotToHybridHopIndex qR j))
  multiRed : ∀ la : Bool,
    FsAdv2OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) w n qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRed la) (R.multiRed la)
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsAdv1OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (R.slotSaltRed (slotToHybridHopIndex qR j))
  lSaltRed : FsAdv1OK (saltPrfWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed R.lSaltRed
  slotWireRed : ∀ j < fsSlotCount qR,
    FsAdv1OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotWireRed (slotToHybridHopIndex qR j))
      (R.slotWireRed (slotToHybridHopIndex qR j))
  lWireRed : FsAdv1OK (wireOtccaSurj ℓ Pt) (gameOf (SlotG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.lWireRed R.lWireRed
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2OK (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j)) (R.prgRedAuth (slotToHybridHopIndex qR j))
  multiRedAuth : ∀ la : Bool,
    FsAdv2OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) w n qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la) (R.multiRedAuth la)

end Bounds

/-! ## 3. Adversary-map simulation (`FsRAMReds.toMaps` = `fsDslMaps`) -/

section Sim

/-- Plain DSL adversary maps of an `FsCostedReds` bundle at FS query fuel `qR`
(definitionally identical to `DslMaps.fsDslMaps`). -/
@[expose] def fsDslMaps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C protoSignalCodec ℓ encT idOf) : FsMaps Pt ℓ where
  pubRed A := R.pubRed.eval (fun _ => A) ()
  prgRedZero m A := fun mt => evalTwoStage1 (R.prgRedZero m) qR false (fun _ => A) mt
  multiRed la A := evalTwoStage1 (R.multiRed la) qR false (fun _ => A) ()
  slotSaltRed m A := (R.slotSaltRed m).eval (fun _ => A) ()
  lSaltRed A := R.lSaltRed.eval (fun _ => A) ()
  slotWireRed m A := (R.slotWireRed m).eval (fun _ => A) ()
  lWireRed A := R.lWireRed.eval (fun _ => A) ()
  prgRedAuth m A := fun mt => evalTwoStage1 (R.prgRedAuth m) qR false (fun _ => A) mt
  multiRedAuth la A := evalTwoStage1 (R.multiRedAuth la) qR false (fun _ => A) ()

/-- Field-by-field agreement of two `FsMaps` bundles on adversary classes `K_fs`, `K_pub`, `K_slot`
at the indices used at fuel `qR` (mirrors `MapsCongr.FsAgree` without importing `MapsCongr`). -/
structure FsMapsAgree {Pt : Type} {ℓ : ℕ}
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop)
    (qR : ℕ) (M M' : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ X, K_fs X → M.pubRed X = M'.pubRed X
  prgRedZero : ∀ j < fsSlotCount qR, ∀ X, K_pub X →
    M.prgRedZero (slotToHybridHopIndex qR j) X = M'.prgRedZero (slotToHybridHopIndex qR j) X
  multiRed : ∀ la X, K_pub X → M.multiRed la X = M'.multiRed la X
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ X, K_slot X →
    M.slotSaltRed (slotToHybridHopIndex qR j) X = M'.slotSaltRed (slotToHybridHopIndex qR j) X
  lSaltRed : ∀ X, K_slot X → M.lSaltRed X = M'.lSaltRed X
  slotWireRed : ∀ j < fsSlotCount qR, ∀ X, K_slot X →
    M.slotWireRed (slotToHybridHopIndex qR j) X = M'.slotWireRed (slotToHybridHopIndex qR j) X
  lWireRed : ∀ X, K_slot X → M.lWireRed X = M'.lWireRed X
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ X, K_pub X →
    M.prgRedAuth (slotToHybridHopIndex qR j) X = M'.prgRedAuth (slotToHybridHopIndex qR j) X
  multiRedAuth : ∀ la X, K_pub X → M.multiRedAuth la X = M'.multiRedAuth la X

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Per-field simulation obligations for a single-stage FS assumption-target reduction on class
`K_in`. Base wire surjection `hI`, verbatim coin forwarding `hIU`, and `AnsOK` of `P.simAdv W` are
supplied unconditionally at call sites. For `lWireRed` (`hI = wireOtccaSurj ℓ Pt`), `RedHolesRB`
only asks for `RedGenOK1` on `init`/`handle`/`finish`, and every `.query` in `fsLWireRedAtomic`
passes `lIds idOf _`, of exact length `66` (`lIds_toList_length`), where `wireOtccaSurj_ofQ_toQ`
gives `ofQ ∘ toQ = id`. -/
structure FsAdv1Sim (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF qOut cc : Nat) (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hw : 23 * w + 30 ≤ 128 * cd.B
  sim : ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I))
      (Q_in : G.Domain → Prop)
      (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
      (Reach : Nat → R.σ.denote → Prop),
    @RedHolesRB _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W I) _ G Cd .unit .unit .bool .bool
      (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in cd.E cd.EC (fsLiftRest1 ℓ Pt P.C P.encT W I R) cd.rc
      ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I)))
      InvN Reach () qF ∧
    (∀ g' x', A g' x'
      ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')) →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u)) ∧
    (∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧
      AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
          (noStbl I) R).eval (fun _ => X) ())
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j))

/-- Per-field simulation obligations for a two-stage FS assumption-target reduction (`multiRed`,
`multiRedAuth`) on class `K_in`. -/
structure FsAdv2Sim (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF qOut cc : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : 28 ≤ cd.B
  hw : 23 * w + 30 ≤ 128 * cd.B
  sim : ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I))
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (InvP : RAMSnapshot numRegs → (fsLiftRest2 ℓ Pt P.C P.encT W I R).π.denote →
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (Reach1 Reach2 : Nat → (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (ReachP : (fsLiftRest2 ℓ Pt P.C P.encT W I R).π.denote →
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYB _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W I) _ G Cd .unit .unit .bool .unit .unit
      .bool (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC (fsLiftRest2 ℓ Pt P.C P.encT W I R) cd.rc
      ((advWire2 ℓ Pt W g () ()).withBridges
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I))
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF () ∧
    (∀ g' x', A g' x'
      ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')) →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        (evalTwoStage1
          (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
            (noStbl I) R) qF false (fun _ => X) ())
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j))

/-- Per-field simulation obligations for a two-stage FS coin-target reduction (`prgRedZero`,
`prgRedAuth`) on class `K_in`, across PRG challenges `rc : BitVec 256 × BitVec 256`. -/
structure FsCoin2Sim (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF cc : Nat) (cd : FsCoin2Code ℓ Pt P.C P.encT)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hw : 23 * w + 30 ≤ 128 * cd.B
  sim : ∀ rc : BitVec 256 × BitVec 256,
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsCoinPadIface ℓ Pt P.C P.encT))
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs → (fsLiftCoin2 ℓ Pt P.C P.encT R).σ.denote → Prop)
      (InvP : RAMSnapshot numRegs → (fsLiftCoin2 ℓ Pt P.C P.encT R).π.denote →
        (fsLiftCoin2 ℓ Pt P.C P.encT R).σ.denote → Prop)
      (Reach1 Reach2 : Nat → (fsLiftCoin2 ℓ Pt P.C P.encT R).σ.denote → Prop)
      (ReachP : (fsLiftCoin2 ℓ Pt P.C P.encT R).π.denote →
        (fsLiftCoin2 ℓ Pt P.C P.encT R).σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYB _ _ _ _ (fsCoinPadIface ℓ Pt P.C P.encT) _ G Cd (.prod BV256 BV256) .unit .bool
      .unit .unit .bool (fsCoinBij ℓ Pt P.C P.encT).domCodec (fsCoinBij ℓ Pt P.C P.encT).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC (fsLiftCoin2 ℓ Pt P.C P.encT R) cd.rc
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIface ℓ Pt P.C P.encT))
        (wireBridgeT (fsCoinPadIface ℓ Pt P.C P.encT)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
    (∀ g' x', A g' x'
      ((fsCoinPadIface ℓ Pt P.C P.encT).dec g' x'
        (coinDflt ℓ Pt ((fsCoinPadIface ℓ Pt P.C P.encT).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simCoin ((fsCoinPadIface ℓ Pt P.C P.encT).enc g' x')) →
      A g' x' ((fsCoinPadIface ℓ Pt P.C P.encT).dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        (evalTwoStage1
          (liftRed2 (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIface ℓ Pt)) R)
          qF false (fun _ => X) rc)
        (fun i => coinCls ℓ Pt j i = true) (![cc] j))

/-- **Remaining simulation obligations for `FsMapsAgree`** on a compiled `FsCostedReds` bundle:
no `WireBij`/`WireSurj`, no `hIU`, and no `AnsOK` hypotheses (`lWireRed` uses `wireOtccaSurj`). -/
structure FsCompileSim {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt) (w qR qep : Nat)
    (cd : FsCompileCode ℓ Pt P.C P.encT) (R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsAdv1Sim P (fsaeadPubWireBij ℓ Pt).toSurj (gameOf (FsG Pt ℓ)) K_fs w qR qR
    (ratchetFsAdapterBudgetN qR qep) cd.pubRed R.pubRed
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2Sim P (gameOf (FsPubG Pt ℓ)) K_pub w qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j)) (R.prgRedZero (slotToHybridHopIndex qR j))
  multiRed : ∀ la : Bool,
    FsAdv2Sim P (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) K_pub w qR qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRed la) (R.multiRed la)
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsAdv1Sim P (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) K_slot w qR qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (R.slotSaltRed (slotToHybridHopIndex qR j))
  lSaltRed : FsAdv1Sim P (saltPrfWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) K_slot w qR qR
    (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed R.lSaltRed
  slotWireRed : ∀ j < fsSlotCount qR,
    FsAdv1Sim P (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) K_slot w qR qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotWireRed (slotToHybridHopIndex qR j))
      (R.slotWireRed (slotToHybridHopIndex qR j))
  lWireRed : FsAdv1Sim P (wireOtccaSurj ℓ Pt) (gameOf (SlotG Pt ℓ)) K_slot w qR qR
    (ratchetFsAdapterBudgetN qR qep) cd.lWireRed R.lWireRed
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2Sim P (gameOf (FsPubG Pt ℓ)) K_pub w qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j)) (R.prgRedAuth (slotToHybridHopIndex qR j))
  multiRedAuth : ∀ la : Bool,
    FsAdv2Sim P (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) K_pub w qR qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la) (R.multiRedAuth la)

end Sim

end Computational.Proofs.WordRAM.Session.FsAssembly
