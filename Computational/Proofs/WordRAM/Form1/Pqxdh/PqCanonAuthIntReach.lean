/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound -- proof-setup: allow-public-import

/-!
# Fixed-Point Shapes `intFpSt` & `intHonFpSt` and 12-Arm Certificates (`PqCanonAuthIntReach`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authHybridStateFixedTy idealShadowTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy muStTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE
  fixedRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roBothAvlTy
  roFixedShadowArmC roRootFixedShadowArmC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmSendKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (hmBaseArmC
  hmPostRunC hmRebuildE liftPrfHmac1 prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindHandleC
  shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (AnsMode B_ad_worst B_byte0 EvalParams Lin10 VShp VShpOK botShp evalCompShp joinShp leShp r01FreeB shiftU0Shp shiftU1Shp shpFitsB w14FreeB wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (evalCompShp_canonPrfHmacC
  queriesInTightB queriesIn_of_queriesInTightB)

/-! ## §3. Kernel-Evaluated Fixed-Point Shapes `intFpSt` & `intHonFpSt` across All 12 `Auth` Arms -/

/-- Full state type of `prfHmac1KeyKindProgH S b` (independent of `S, b`). -/
abbrev HmFullStTy : Ty pqAtomicSig :=
  .prod (.prod (embedTy hmStTy) roBothAvlTy) shA

/-- Standard linear ceilings for `evalCompShp` on `prfHmac1KeyKindProgH` (parametric in `W0 = n / 9`). -/
@[expose] def B_mk0   : Lin10 := Lin10.const 14563
@[expose] def B_dom0  : Lin10 := Lin10.wireW 1
@[expose] def B_ad_short : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 63000⟩
@[expose] def B_pend_arg : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 16000⟩
@[expose] def B_pend_expr : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 970000⟩
@[expose] def L_list0 : Lin10 := ⟨4, 4, 4, 0, 0, 0, 0, 0, 2, 2, 512⟩
@[expose] def N_nat0  : Lin10 := ⟨2 ^ 18, 2 ^ 18, 4, 0, 0, 0, 0, 40, 1024, 1024, 2 ^ 33⟩

/-- Query-argument shapes for the 12 individual `dispatchAuthQ` arms at `SetupFits32 S` and
`((authGame S).encQ t).length ≤ n` (`W0 = n / 9`). -/
@[expose] def nat32Shp : VShp := .nat (Lin10.const (2 ^ 32))

@[expose] def qSendBundleShp : VShp :=
  .prod (.bytes Lin10.wire1)
    (.prod .fixed
      (.prod (.bytes (Lin10.wireW 1))
        (.prod (.bytes (Lin10.wireW 1))
          (.prod (.opt (.prod .fixed (.bytes (Lin10.wireW 1))))
            (.prod .fixed (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))))))))

@[expose] def qSendArgShp : VShp :=
  .prod nat32Shp (.prod nat32Shp
    (.prod qSendBundleShp (.prod (.bytes Lin10.wire2) (.bytes Lin10.wire3))))

@[expose] def qRecvHdrShp : VShp :=
  .prod (.bytes Lin10.wire1)
    (.prod (.bytes (Lin10.wireW 1))
      (.prod .fixed (.prod (.opt .fixed) (.prod .fixed (.bytes (Lin10.wireW 1))))))

@[expose] def qRecvMsgShp : VShp :=
  .prod qRecvHdrShp
    (.prod (.bytes Lin10.wire2) (.prod (.bytes Lin10.wire3) (.bytes Lin10.wire4)))

@[expose] def qRecvArgShp : VShp :=
  .prod nat32Shp (.prod nat32Shp (.prod nat32Shp qRecvMsgShp))

@[expose] def qFullShp : VShp :=
  .sum nat32Shp
  (.sum nat32Shp
  (.sum (.prod nat32Shp nat32Shp)
  (.sum (.prod nat32Shp (.prod nat32Shp nat32Shp))
  (.sum qSendArgShp
  (.sum qSendArgShp
  (.sum qRecvArgShp
  (.sum qRecvArgShp
  (.sum (.bytes (Lin10.wireW 1))
  (.sum (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1)))
  (.sum .fixed (.bytes (Lin10.wireW 1))))))))))))

/-- The 12 individual arms of `prfHmacKindHandleC S F` (matching `dispatchAuthQ` 1:1). -/
@[expose] def hmOnlineArmC (S : Setup) (F : AuthKindFuels) {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy →
      Var Γ₃ muStTy → Var Γ₄ arg → Var Γ₅ idealShadowTy →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy hmStTy))
    (liftPrfHmac1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun jt =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun mst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (preStep jt fhst mst x sh)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

@[expose] def hmArm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (hmBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))

@[expose] def hmArm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (hmBaseArmC S (fun fhst u => corruptFixedKB F fhst u))

@[expose] def hmArm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (hmBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))

@[expose] def hmArm4 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (hmBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))

@[expose] def hmArm5 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  hmOnlineArmC S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh)

@[expose] def hmArm6 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  hmOnlineArmC S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh)

@[expose] def hmArm7 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  hmOnlineArmC S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh)

@[expose] def hmArm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  hmOnlineArmC S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh)

@[expose] def hmArm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [PB 192, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def hmArm10 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def hmArm11 (S : Setup) :
    Comp pqAtomicOps pqPrfHmacIface [.unit, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (.ret (.pair aNoneAtomicE .v1))

@[expose] def hmArm12 (S : Setup) :
    Comp pqAtomicOps pqPrfHmacIface [PB 32, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy) :=
  shadowArmC (hmBaseArmC S (fun fhst sk => registerFixedKB fhst sk))

@[expose] def sndShp (s : VShp) : VShp :=
  match s with
  | .prod _ s2 => s2
  | _ => botShp HmFullStTy

/-- Worst-case fixed-point state shape across `init` and all 12 `handle` arms (`cap ≤ 2 ^ 23`). -/
@[expose] def intFpSt : VShp :=
  (.prod (.prod (.prod (.nat ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.prod (.prod (.prod
  .fixed (.prod .fixed (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.nat ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) .fixed)))))) (.prod (.list ⟨1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)
  (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩) (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩)
  .fixed)))))))) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)
  (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩))) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) .fixed)))) (.prod (.list ⟨1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))))))
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0⟩) (.prod (.opt (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0⟩) (.prod .fixed (.prod .fixed (.prod .fixed (.prod (.bytes ⟨0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod .fixed
  .fixed)))))))))))) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.sum (.prod (.nat ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0⟩))))))) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.nat ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)))) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)))) (.prod (.list ⟨1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod
  .fixed (.prod .fixed (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩))))) (.prod (.list ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0⟩ (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) .fixed))))))))) (.prod (.list ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0⟩ (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  .fixed)))))))) (.prod (.list ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod .fixed (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0⟩)))))))))) (.prod (.list ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod .fixed (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))))))))) (.prod (.list ⟨1, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0⟩ (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 87411⟩) (.prod (.bytes ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.bytes ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 32⟩))))) (.prod (.list ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 32⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14563⟩))
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32⟩)))) (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  14563⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩))))))))))))))))))) (.prod (.list ⟨1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))))))
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 29127⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩))))) (.prod (.list ⟨1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0⟩ (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩))))))) (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩ (.prod (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)
  (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))))) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0⟩) (.prod (.opt (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩)) (.prod (.bytes ⟨0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29127⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  14563⟩) (.prod (.opt (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 932067⟩)) (.prod (.bytes ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 932067⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 961715⟩) (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 932075⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0⟩) (.prod (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 32⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩))) (.prod (.bytes ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩)
  (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 14563⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩)))))))))))))))))))))))))) (.prod
  (.nat ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  (.prod (.prod (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))))) (.opt (.bytes ⟨0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 932067⟩))) (.prod (.nat ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod
  (.tbl (.tbl (.opt (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))) (.prod (.tbl (.tbl (.opt (.nat
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)))) (.tbl (.opt (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩))))))))) (.prod (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.sum (.sum (.prod (.nat
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩))
  (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0⟩)))))) (.nat ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) (.prod (.nat ⟨1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16⟩)))))) (.prod (.list ⟨1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.sum (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩)) (.sum
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))))))
  (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  961715⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 932075⟩)))) (.prod (.list ⟨1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0⟩ (.prod (.nat ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 15448⟩) (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩)))) .fixed))))) (.prod
  (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨1, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0⟩) (.prod (.tbl (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 87411⟩) (.prod (.bytes ⟨0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.bytes ⟨0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩))))) (.tbl (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨801, 801, 0, 0, 0, 0, 0, 0, 0, 0,
  0⟩))))))) (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨1, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0⟩) (.prod (.tbl (.prod (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 32⟩) (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14563⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩)
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩)))) (.tbl (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0,
  0, 0, 0⟩) (.prod (.nat ⟨401, 401, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨801, 801, 0, 0, 0, 0, 0,
  0, 0, 0, 0⟩))))))))) (.list ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (.prod (.prod (.sum (.prod (.nat
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩))
  (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967296⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4294967296⟩)) (.sum (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))) (.prod (.nat ⟨0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0⟩) (.prod (.nat ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (.nat ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0⟩)))))) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod
  (.opt (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 29127⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.opt (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 932067⟩)) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  932067⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 961715⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 932075⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) (.prod (.prod
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩)
  (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩))) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.bytes
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩)))))))))))))))))))))) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14563⟩) (.prod (.bytes ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14563⟩) (.opt (.bytes ⟨0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 14563⟩)))))))

theorem intFpSt_meta_ok :
    wfShp HmFullStTy intFpSt = true ∧
    shpFitsB B_byte0 L_list0 N_nat0 intFpSt = true ∧
    w14FreeB intFpSt = true ∧
    r01FreeB intFpSt = true := by
  decide

/-- Helper: check an `init` computation against a target state shape `st`. -/
@[expose] def checkInitB (mode : AnsMode) (B_byte : Lin10) (st : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit HmFullStTy)) : Bool :=
  let r := evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0 [.fixed] c
  r.1 && leShp (sndShp r.2) st

/-- Helper: check a `handle` arm against `(st_in, st_out)` and response byte ceiling `B_resp`. -/
@[expose] def checkArmB (mode : AnsMode) (B_byte B_ad : Lin10) (st_in st_out : VShp) (B_resp : Lin10)
    (argShp : VShp) {argT : Ty pqAtomicSig} {S : Setup}
    (c : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy)) : Bool :=
  let r := evalCompShp false mode B_byte B_mk0 B_dom0 B_ad B_byte L_list0 N_nat0
    [argShp, st_in, qFullShp] c
  match r.2 with
  | .prod rShp sOut =>
      r.1 && leShp sOut st_out && shpFitsB B_resp L_list0 N_nat0 rShp
  | _ => false

/-- Helper: check `finish` at tight `(B_byte, B_arg)` bounds. -/
@[expose] def checkFinB (mode : AnsMode) (B_byte B_arg : Lin10) (st_in : VShp)
    (c : Comp pqAtomicOps pqPrfHmacIface [HmFullStTy, .bool] .bool) : Bool :=
  (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_arg L_list0 N_nat0 [st_in, .fixed] c).1

theorem checkInitB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte : Lin10} {st : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [.unit] (.prod .unit HmFullStTy)}
    (hq : queriesInTightB c = true) (hok : checkInitB mode B_byte st c = true) :
    checkInitB mode B_byte st (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false mode B_byte B_mk0 B_dom0 B_byte B_byte L_list0 N_nat0
      [.fixed] c).1 = true := by
    simp only [checkInitB, Bool.and_eq_true] at hok; exact hok.1
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [.fixed]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkInitB] at hok ⊢
  rwa [hEq]

theorem checkFinB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_arg : Lin10} {st_in : VShp}
    {c : Comp pqAtomicOps pqPrfHmacIface [HmFullStTy, .bool] .bool}
    (hq : queriesInTightB c = true) (hok : checkFinB mode B_byte B_arg st_in c = true) :
    checkFinB mode B_byte B_arg st_in (canonPrfHmacC tightWidths c) = true := by
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [st_in, .fixed]
    (queriesIn_of_queriesInTightB c hq) hok
  dsimp only [checkFinB] at hok ⊢
  rwa [hEq]

theorem checkArmB_canon {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_ad : Lin10} {st_in st_out : VShp} {B_resp : Lin10}
    {argShp : VShp} {argT : Ty pqAtomicSig} {S : Setup}
    {c : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy)}
    (hq : queriesInTightB c = true)
    (hok : checkArmB mode B_byte B_ad st_in st_out B_resp argShp c = true) :
    checkArmB mode B_byte B_ad st_in st_out B_resp argShp (canonPrfHmacC tightWidths c) = true := by
  have h1 : (evalCompShp false mode B_byte B_mk0 B_dom0 B_ad B_byte L_list0 N_nat0
      [argShp, st_in, qFullShp] c).1 = true := by
    dsimp only [checkArmB] at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok; exact hok.1.1
    · exact Bool.noConfusion hok
  have hEq := evalCompShp_canonPrfHmacC tightWidths hmode c false [argShp, st_in, qFullShp]
    (queriesIn_of_queriesInTightB c hq) h1
  dsimp only [checkArmB] at hok ⊢
  rwa [hEq]

@[expose] def B_resp_on_worst : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 965000⟩
@[expose] def B_resp_off_worst : Lin10 := Lin10.const 29127
@[expose] def B_resp_ro32 : Lin10 := Lin10.const 32

theorem hmInit_queriesInTightB (S : Setup) (b : QueryBudget) :
    queriesInTightB (prfHmac1KeyKindProgH S b).init = true := by
  as_aux_lemma => kernel_rfl

theorem hmFinish_queriesInTightB (F : AuthKindFuels) :
    queriesInTightB (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F)) = true := by
  as_aux_lemma => kernel_rfl

theorem hmArms_queriesInTightB (S : Setup) (F : AuthKindFuels) :
    queriesInTightB (hmArm1 S F) = true ∧
    queriesInTightB (hmArm2 S F) = true ∧
    queriesInTightB (hmArm3 S F) = true ∧
    queriesInTightB (hmArm4 S F) = true ∧
    queriesInTightB (hmArm5 S F) = true ∧
    queriesInTightB (hmArm6 S F) = true ∧
    queriesInTightB (hmArm7 S F) = true ∧
    queriesInTightB (hmArm8 S F) = true ∧
    queriesInTightB (hmArm9 S F) = true ∧
    queriesInTightB (hmArm10 S F) = true ∧
    queriesInTightB (hmArm11 S) = true ∧
    queriesInTightB (hmArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem hmInit_raw_worst_ok (S : Setup) (b : QueryBudget) :
    checkInitB .worst B_byte0 intFpSt (prfHmac1KeyKindProgH S b).init = true := by
  as_aux_lemma => kernel_rfl

theorem hmInit_worst_ok (S : Setup) (b : QueryBudget) :
    checkInitB .worst B_byte0 intFpSt (prfHmac1KeyKindProgH S b).init = true ∧
    checkInitB .worst B_byte0 intFpSt (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).init) = true :=
  ⟨hmInit_raw_worst_ok S b,
    checkInitB_canon (Or.inl rfl) (hmInit_queriesInTightB S b) (hmInit_raw_worst_ok S b)⟩

theorem hmFinish_raw_tight_ok (F : AuthKindFuels) :
    checkFinB .worst B_pend_expr B_pend_arg intFpSt (shadowFstC (prfHmacKindFinishC F)) = true := by
  as_aux_lemma => kernel_rfl

theorem hmFinish_tight_ok (F : AuthKindFuels) :
    checkFinB .worst B_pend_expr B_pend_arg intFpSt (shadowFstC (prfHmacKindFinishC F)) = true ∧
    checkFinB .worst B_pend_expr B_pend_arg intFpSt
      (canonPrfHmacC tightWidths (shadowFstC (prfHmacKindFinishC F))) = true :=
  ⟨hmFinish_raw_tight_ok F,
    checkFinB_canon (Or.inl rfl) (hmFinish_queriesInTightB F) (hmFinish_raw_tight_ok F)⟩

theorem hmArms_raw_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intFpSt
    let s2 := shiftU1Shp intFpSt
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst nat32Shp (hmArm1 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst nat32Shp (hmArm2 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.prod nat32Shp nat32Shp) (hmArm3 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (hmArm4 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qSendArgShp (hmArm5 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qSendArgShp (hmArm6 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qRecvArgShp (hmArm7 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qRecvArgShp (hmArm8 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s2 B_resp_ro32 (.bytes (Lin10.wireW 1)) (hmArm9 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s2 B_resp_ro32 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (hmArm10 S F) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst .fixed (hmArm11 S) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.bytes (Lin10.wireW 1)) (hmArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem hmArms_worst_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intFpSt
    let s2 := shiftU1Shp intFpSt
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst nat32Shp (canonPrfHmacC tightWidths (hmArm1 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst nat32Shp (canonPrfHmacC tightWidths (hmArm2 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (hmArm3 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (hmArm4 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (hmArm5 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (hmArm6 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (hmArm7 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (hmArm8 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s2 B_resp_ro32 (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (hmArm9 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s2 B_resp_ro32 (.prod (.bytes (Lin10.wireW 1)) (.bytes (Lin10.wireW 1))) (canonPrfHmacC tightWidths (hmArm10 S F)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst .fixed (canonPrfHmacC tightWidths (hmArm11 S)) = true ∧
    checkArmB .worst B_byte0 B_ad_worst intFpSt s1 B_resp_off_worst (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (hmArm12 S)) = true := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hmArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hmArms_raw_worst_ok S F
  exact ⟨checkArmB_canon (Or.inl rfl) q1 r1, checkArmB_canon (Or.inl rfl) q2 r2,
    checkArmB_canon (Or.inl rfl) q3 r3, checkArmB_canon (Or.inl rfl) q4 r4,
    checkArmB_canon (Or.inl rfl) q5 r5, checkArmB_canon (Or.inl rfl) q6 r6,
    checkArmB_canon (Or.inl rfl) q7 r7, checkArmB_canon (Or.inl rfl) q8 r8,
    checkArmB_canon (Or.inl rfl) q9 r9, checkArmB_canon (Or.inl rfl) q10 r10,
    checkArmB_canon (Or.inl rfl) q11 r11, checkArmB_canon (Or.inl rfl) q12 r12⟩

/-! ## §4. Shared State Invariant `HmReach2` (`hmN0`, `hmBaseParams`) -/

@[expose] def hmN0 (_S : Setup) (b : QueryBudget) : Nat :=
  max 1 b.q_total

@[expose] def hmBaseParams (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat) : EvalParams :=
  { u0 := c0, u1 := c1, N0 := hmN0 S b,
    w1 := 0, w2 := 0, w3 := 0, w4 := 0,
    W0 := q_cap / 9, r0 := 0, r1 := 0 }

@[expose] def HmReach2 (S : Setup) (b : QueryBudget) (q_cap c0 c1 : Nat)
    (s : HmFullStTy.denote) : Prop :=
  VShpOK (hmBaseParams S b q_cap c0 c1) HmFullStTy s intFpSt

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach

