/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryPad  -- proof-setup: allow-public-import statements mention padIface/padPrimBij/padCoinIface/coinWireBij
public import Computational.Proofs.WordRAM.Session.LiftCompileSess2  -- proof-setup: allow-public-import statements mention liftRestRed/liftRestRed2/BridgeCompatJ/compileRed2B
public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import statements mention WireSurj/WireIso.ofSurj
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import statements mention runAdv/runAdv2/runCoin2/AdvRedOK/AdvRed2OK/CoinRed2OK

/-!
# Lift-and-compile with a **partial** table onto the Session wires (SC2)

Untrusted, proofs only. The partial-table analogue of `LiftCompileSess` / `LiftCompileSess2`: a DSL
reduction over `I` whose op table `tbl` covers only part of `sessPrimSpec` (FS: `ptEnc` and the
symmetric ops; Fig8: also the group ops; ...) is lifted with `tbl` plus one rest tag per uncovered
`SessOp` (`OpQueryPad.padRestL`, `padIface`), compiled against the pull-back codecs of
`padWireSurj c I hI`, and transported along `WireIso.ofSurj` onto the trusted wires of
`Specifications/Session/HeadlineRAM.lean`. Generic over the cover `c : SessCover _ _ _ tbl`, so the
FS (`fsCover`), Fig8 (`fig8Cover`) and Spk lanes get these by instantiation.

Assumption target (`unifSpec + (sessPrimSpec + W)`). The base interface `I` need only carry a
**wire surjection** `WireSurj W I` (not a bijection), so lossy trusted encodings such as
`fitBytesN 66` in `wireOtccaTargetIface` are allowed:
* `padWireSurj`: the padded wire surjection.
* `pad_bridgeCompat`, `runAdv_padCompileB`, `advRedOK_padCompileB`, `runAdv2_padCompile2B`,
  `advRed2OK_padCompile2B`.

Coins target (`unifSpec + sessPrimSpec`, base interface with no tags, e.g. `coinOnlyBaseIface`):
* `coin_bridgeCompat`, `runCoin2_coinCompile2B`, `coinRed2OK_coinCompile2B`.

Primitive answerer discharge (`AnsOK` for `P.simAdv W` and `P.simCoin`):
* `primDet_simAdv`, `primDet_simCoin`, `ansOK_fsTbl_simAdv`, `ansOK_fsTbl_simCoin`,
  `ansOK_fig8Tbl_simAdv`, `ansOK_fig8Tbl_simCoin`.
-/

public section

set_option autoImplicit false

open _root_.MainSecurity (BitCodec LawfulBitCodec CanonBitCodec RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin GameWireCodec RAMStage1ChainHaltsWithin)
open _root_.MainSecurity.RAMBound (ramBudget ramTime ramBudget2 unifBridge)
open _root_.ReductionDsl (Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction atomicSig)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl liftRed AnsOK WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl TblOK PrimDet fsTbl fig8Tbl fsTbl_ok
  fig8Tbl_ok)
open Computational.Proofs.ReductionDsl.OpQueryPad (SessCover padRestL padIface padPrimBij
  coinEmb primEmbR padRestC padCoinIface coinWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij WireIso.ofBij_bridge)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj WireSurj.lift WireIso.ofSurj
  WireIso.ofSurj_bridge)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2
 liftRest_capQ_eq compileJ_bounded compileRed2B_totalTime_ramTime)
open Computational.Proofs.WordRAM.Session.LiftCompileSess2 (liftRest2_capQ_shared_eq)
open CryptoVerification.E2E.RAM (SessPrimArgs runAdv runAdv2 runCoin2 advWire advWire2 coinWire2
  advCls advDflt coinCls coinDflt AdvRedOK AdvRed2OK CoinRed2OK)
open SessionPrim (sessPrimSpec sessPrimImpl isSessPrimSample)

namespace Computational.Proofs.WordRAM.Session.LiftCompilePad

open OracleComp OracleSpec

/-! ## 1. Assumption target: `unifSpec + (sessPrimSpec + W)` -/

section Adv

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
  {c : SessCover ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) tbl}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

variable (ℓ Pt W c I) in
/-- The padded wire surjection: the cover's primitive bijection lifted with a `W`-surjection of
`I`. -/
@[expose] def padWireSurj (hI : WireSurj W I) :
    WireSurj (sessPrimSpec ℓ Pt + W) (padIface ℓ Pt W c I) :=
  WireSurj.lift (padPrimBij ℓ Pt W c I) hI

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [(t : ιW) → Inhabited (W t)] in
/-- **Bridge compatibility of the padded wire surjection** with the trusted `unifBridge`, when `I`
forwards coins verbatim. -/
theorem pad_bridgeCompat (hI : WireSurj W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _ (padIface ℓ Pt W c I)
      (padWireSurj ℓ Pt W c I hI).domCodec (padWireSurj ℓ Pt W c I hI).pairCodec _ _ _ _
      (WireIso.ofSurj (padWireSurj ℓ Pt W c I hI))
      (unifBridge (sessPrimSpec ℓ Pt + W)) :=
  WireIso.ofSurj_bridge _ _
    (fun u => by
      show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)
      rw [hIU u]
      simp [unifBridge, TEmbed.impl, TEmbed.mid])
    (fun _ => rfl)

section OneStage

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

end OneStage

section TwoStage

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

end TwoStage

end Adv

/-! ## 2. Coins target: `unifSpec + sessPrimSpec` -/

section Coin

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {O : Ops (atomicSig ℓ Pt)} {tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt)}
  {c : SessCover ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) tbl}
  {I : Iface (atomicSig ℓ Pt) unifSpec} [IsEmpty I.Tag]

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **Bridge compatibility of the coin-target wire bijection** with `unifBridge (sessPrimSpec)`,
when `I` forwards coins verbatim. -/
theorem coin_bridgeCompat
    (hIU : ∀ u, I.fwdU u = (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u))) :
    @BridgeCompatJ _ _ _ (padCoinIface ℓ Pt c I)
      (coinWireBij ℓ Pt c I).domCodec (coinWireBij ℓ Pt c I).pairCodec _ _ _ _
      (WireIso.ofBij (coinWireBij ℓ Pt c I)) (unifBridge (sessPrimSpec ℓ Pt)) :=
  WireIso.ofBij_bridge _ _
    (fun u => by
      show _ = simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl (I.fwdU u)
      rw [hIU u]
      simp [unifBridge, TEmbed.impl, coinEmb])
    (fun _ => rfl)

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

/-- **`runCoin2` of the coin-target lifted, compiled two-stage reduction is the DSL two-stage
run** (shared primitive budget over both stages, stage 2 at `()`). -/
theorem runCoin2_coinCompile2B {B w : Nat}
    [iD : BitCodec (Σ g : (padCoinIface ℓ Pt c I).Tag, ((padCoinIface ℓ Pt c I).dom g).denote)]
    [iP : BitCodec (Σ q : (Σ g : (padCoinIface ℓ Pt c I).Tag,
      ((padCoinIface ℓ Pt c I).dom g).denote), (wireSpec (padCoinIface ℓ Pt c I)).Range q)]
    (hiD : iD = (coinWireBij ℓ Pt c I).domCodec)
    (hiP : iP = (coinWireBij ℓ Pt c I).pairCodec)
    (hIU : ∀ u, I.fwdU u = (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u)))
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (padCoinIface ℓ Pt c I)}
    {Q_in : G.Domain → Prop} {YOK : Unit → Prop}
    {E : ExtCode O} {EC : ExtCodeC O (padCoinIface ℓ Pt c I)}
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote)
    (cc : Nat)
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit .bool) (rc : RedCode2)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs →
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).σ.denote → Prop)
    (InvP : RAMSnapshot numRegs →
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).π.denote →
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).σ.denote → Prop)
    (Reach1 Reach2 : Nat →
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).σ.denote → Prop)
    (ReachP :
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).π.denote →
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
        R).σ.denote → Prop)
    (x : rIn.denote) (qF : Nat)
    (h : RedHoles2NYB B w RAMMacros.none enc A Q_in YOK E EC
      (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov) R) rc
      ((coinWire2 ℓ Pt g dIn dA).withBridges
        (wireBridgeT (padCoinIface ℓ Pt c I)) (wireBridgeT (padCoinIface ℓ Pt c I)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    (hA : AnsOK I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) P.simCoin)
    (hd : ∀ g' x', A g' x'
      ((padCoinIface ℓ Pt c I).dec g' x' (coinDflt ℓ Pt ((padCoinIface ℓ Pt c I).enc g' x'))))
    (himpl : ∀ g' x' u, u ∈ support (P.simCoin ((padCoinIface ℓ Pt c I).enc g' x')) →
      A g' x' ((padCoinIface ℓ Pt c I).dec g' x' u))
    (hy : YOK ())
    (hY : ∀ j, IsQueryBoundP
      ((liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
          R).eval1 Adv x qF (coinWire2 ℓ Pt g dIn dA).cAOut.defaultVal >>= fun o =>
        (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov)
          R).eval2 o.2 () qF (coinWire2 ℓ Pt g dIn dA).cAOut.defaultVal)
      (fun i => coinCls ℓ Pt j i = true) (![cc] j)) :
    runCoin2 P g dIn dA w qF cc
        (compileRed2B B w E EC
          (liftRestRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) (padRestC ℓ Pt c.cov) R)
          rc)
        Adv x =
      (R.eval1 Adv x qF (coinWire2 ℓ Pt g dIn dA).cAOut.defaultVal >>= fun o =>
        R.eval2 o.2 () qF (coinWire2 ℓ Pt g dIn dA).cAOut.defaultVal) := by
  subst hiD hiP
  let _ := (coinWireBij ℓ Pt c I).domCodec
  let _ := (coinWireBij ℓ Pt c I).pairCodec
  have key := liftRest2_capQ_shared_eq R rc
    (WireIso.ofBij (coinWireBij ℓ Pt c I)) (WireIso.ofBij (coinWireBij ℓ Pt c I))
    (coinWire2 ℓ Pt g dIn dA) (coin_bridgeCompat hIU) (coin_bridgeCompat hIU)
    Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF x h hB hw Adv hG hA
    (QueryImpl.id' unifSpec) (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
    hd (by simpa [QueryImpl.apply_compose, simulateQ_id'] using himpl) () hy hY
  rw [QueryImpl.simulateQ_compose, simulateQ_id', simulateQ_id'] at key
  exact key

end Coin

/-! ## 3. Primitive answerer discharge (`AnsOK` for `P.simAdv` and `P.simCoin`) -/

section AnsOK

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (P : SessPrimArgs ℓ Pt)

/-- `P.simAdv W` answers every non-sampling `sessPrimSpec` query by `SessOp.eval`. -/
theorem primDet_simAdv {ιW : Type} (W : OracleSpec ιW) :
    PrimDet ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam (P.simAdv W) := by
  rintro ⟨o, x⟩ h
  cases o <;>
    simp_all [SessPrimArgs.simAdv, SessPrimArgs.impl, sessPrimImpl, TEmbed.primL, isSessPrimSample]

/-- `P.simCoin` answers every non-sampling `sessPrimSpec` query by `SessOp.eval`. -/
theorem primDet_simCoin :
    PrimDet ℓ Pt (primEmbR (sessPrimSpec ℓ Pt))
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam P.simCoin := by
  rintro ⟨o, x⟩ h
  cases o <;>
    simp_all [SessPrimArgs.simCoin, SessPrimArgs.impl, sessPrimImpl, primEmbR, isSessPrimSample]

/-- Any `TblOK` table over `P.simAdv W` gives `AnsOK` (with `noStbl`). -/
theorem ansOK_simAdv_of_tblOK {ιW : Type} {W : OracleSpec ιW} {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (ht : TblOK O tbl (P.simAdv W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) (P.simAdv W) where
  emb
    | .inl u => by simp [TEmbed.mid, SessPrimArgs.simAdv]
    | .inr t => by simp [TEmbed.mid, SessPrimArgs.simAdv]
  op := ht.ansOp
  samp _ h := nomatch h

/-- Any `TblOK` table over `P.simCoin` gives `AnsOK` (with `noStbl`). -/
theorem ansOK_simCoin_of_tblOK {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt)}
    (I : Iface (atomicSig ℓ Pt) unifSpec) (ht : TblOK O tbl P.simCoin) :
    AnsOK I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) P.simCoin where
  emb u := by simp [coinEmb, SessPrimArgs.simCoin]
  op := ht.ansOp
  samp _ h := nomatch h

/-- `AnsOK` of `fsTbl` against `P.simAdv W`. -/
theorem ansOK_fsTbl_simAdv {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK I (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) P.C P.encT) (noStbl I) (P.simAdv W) :=
  ansOK_simAdv_of_tblOK P I (fsTbl_ok (primDet_simAdv P W))

/-- `AnsOK` of `fsTbl` against `P.simCoin`. -/
theorem ansOK_fsTbl_simCoin (I : Iface (atomicSig ℓ Pt) unifSpec) :
    AnsOK I (coinEmb (sessPrimSpec ℓ Pt))
      (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) P.C P.encT) (noStbl I) P.simCoin :=
  ansOK_simCoin_of_tblOK P I (fsTbl_ok (primDet_simCoin P))

end AnsOK

end Computational.Proofs.WordRAM.Session.LiftCompilePad
