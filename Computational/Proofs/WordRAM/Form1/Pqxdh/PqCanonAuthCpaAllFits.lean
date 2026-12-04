/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Post-Fixed-Point `auCpaStShp`, `auCpaPayShp`, & Per-Arm Machine Checks (`PqCanonAuthCpaAllFits`)

**Not trusted.** Untrusted proof module (`std3` axioms only).

The per-arm `checkPostB … = true` machine checks (`check_*`) live in
`PqCanonAuthCpaAllFitsChkA`..`PqCanonAuthCpaAllFitsChkD` (split out for build time).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits

set_option linter.constructorNameAsVariable false

open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup authMaxAdLen authMaxMsgLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy cpaStTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authStateTy idealAuthSessionTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy corruptFixedKB fixedRoCacheE fixedRootRoCacheE genOpkFixedKB genSpkFixedKB
  initPrin1KeyFixedKB registerFixedKB roBothAvlTy roFixedShadowArmC roRootFixedShadowArmC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (cpaBaseArmC
  cpaKindChDoneC cpaKindInitC cpaKindResumeC cpaRebuildE cpaRecvArmC cpaSendSlotKB liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (BLen BLen.const compGrow CtxLev
  evalCompLev tyAllowedB TyLev tyLevConst tyLevLeNormB tyLevOkB tyLevZero)

/-! ## §2. Post-Fixed-Point `auCpaStShp`, `auCpaPayShp`, & Per-Arm Machine Checks -/

section ShapesAndChecks

abbrev c0B   : BLen := BLen.const 0
abbrev c16B  : BLen := BLen.const 16
abbrev c32B  : BLen := BLen.const 32
abbrev cPkB  : BLen := BLen.const 14563
abbrev cKemB : BLen := BLen.const 29127
abbrev cVarB : BLen := BLen.const 932068
abbrev gInB  : BLen := ⟨0, 0, 0, 0, 1, 0⟩
abbrev gYB   : BLen := ⟨0, 0, 0, 0, 0, 1⟩
abbrev gRoB  : BLen := ⟨87411, 0, 0, 0, 1, 0⟩
abbrev gPkB  : BLen := ⟨14563, 0, 0, 0, 1, 0⟩

@[expose] def principalEntryShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.principalEntryTy) :=
  (c32B, (cPkB, (c32B, (cPkB, ()))))

@[expose] def spkBundleEntryShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.spkBundleEntryTy) :=
  (c32B, (cPkB, (cPkB, (cKemB, (cKemB, (cPkB, ()))))))

@[expose] def opkEntryShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.opkEntryTy) :=
  (c32B, (cPkB, ()))

@[expose] def authSessionEntryShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
  (tyLevZero _, (gInB, (gInB, (gInB, (gInB, ((), ((), ((), (c32B, (c32B, ((), ())))))))))))

@[expose] def roCacheShp : TyLev (.list (.prod (PB 192) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.drKeyTy))) :=
  (gRoB, (cPkB, (cPkB, cPkB)))

@[expose] def rootRoCacheShp : TyLev (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))) :=
  ((gPkB, gPkB), (cPkB, cPkB))

@[expose] def authStateShp : TyLev (embedTy authStateTy) :=
  let evShp := ⟨932068, 0, 0, 0, 1, 1⟩
  ((), ((), (((), principalEntryShp), ((((), ()), spkBundleEntryShp), ((((), ((), ())), opkEntryShp),
    (authSessionEntryShp, (tyLevZero _, (tyLevZero _, (tyLevZero _,
      (((), ((), ((), gInB))),
       (tyLevConst evShp _, (tyLevConst evShp _, (tyLevConst evShp _, (tyLevConst evShp _,
         (roCacheShp, (rootRoCacheShp, (gPkB, gPkB)))))))))))))))))

@[expose] def initKemRecShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy) :=
  (tyLevZero _, (gInB, (cKemB, cKemB)))

@[expose] def recvKemRecShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordTy) :=
  ((), ((), (cKemB, (cKemB, (gInB, cPkB)))))

@[expose] def idealSessionShp (spqrSendCap : Nat) : TyLev (embedTy idealAuthSessionTy) :=
  let cSp := BLen.const spqrSendCap
  let gAd : BLen := ⟨30000 + spqrSendCap, 0, 0, 0, 1, 0⟩
  (tyLevZero _, (cPkB, (gInB, (gInB, (gInB, (cPkB, (gInB, (cKemB, (cPkB,
    (cSp, (cSp, (gAd, (⟨932068, 0, 0, 0, 0, 1⟩, (c0B,
      ((cPkB, (cPkB, cPkB)),
       (cPkB, (cPkB, (cPkB, (cPkB, (c32B, (c32B, c16B)))))))))))))))))))))

@[expose] def mkSaltCacheShp : TyLev (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkSaltCacheTy) :=
  ((tyLevZero _, cVarB), ((), (cPkB, (cPkB, cPkB))))

@[expose] def fhstShp (spqrSendCap : Nat) : TyLev authFixedAtomicTy :=
  ((authStateShp, (initKemRecShp, (recvKemRecShp, idealSessionShp spqrSendCap))),
   ((), (mkSaltCacheShp, tyLevZero _)))

@[expose] def cpaStShp (spqrSendCap : Nat) : TyLev (embedTy cpaStTy) :=
  ((), ((), fhstShp spqrSendCap))

@[expose] def roBothAvlShp : TyLev roBothAvlTy :=
  (((), ((), (roCacheShp, tyLevZero _))), ((), ((), (rootRoCacheShp, tyLevZero _))))

@[expose] def shShp (spqrSendCap : Nat) : TyLev shA :=
  (idealSessionShp spqrSendCap, (cPkB, (cPkB, cPkB)))

@[expose] def auCpaStShp (spqrSendCap : Nat) :
    TyLev (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA) :=
  ((cpaStShp spqrSendCap, roBothAvlShp), shShp spqrSendCap)

@[expose] def auCpaPayShp (spqrSendCap : Nat) : TyLev (embedTy cpaPayloadTy) :=
  let cSp := BLen.const spqrSendCap
  let gAd : BLen := ⟨30000 + spqrSendCap, 0, 0, 0, 1, 0⟩
  (tyLevZero _, (principalEntryShp, (((), principalEntryShp),
    (tyLevConst gInB _, ((gInB, gInB),
      ((c32B, (cPkB, (cKemB, (cKemB, (c32B, cPkB))))),
       ((cPkB, (cPkB, cPkB)),
        ((cPkB, (cPkB, (cPkB, cPkB))),
         (cSp, (cSp, (gAd, (tyLevZero _, (roCacheShp, rootRoCacheShp)))))))))))))

@[expose] def auCpaRespShp : TyLev authRespAtomicTy :=
  tyLevConst ⟨1000000, 0, 0, 0, 2, 1⟩ authRespAtomicTy

@[expose] def auCpaChOutShp (spqrSendCap : Nat) :
    TyLev (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))) :=
  (⟨30000 + spqrSendCap, 0, 0, 0, 1, 0⟩, (⟨1, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 1, 0⟩))

@[expose] def auCpaRecvQShp : TyLev authRecvQAtomicTy :=
  ((), ((), ((), ((⟨0, 1, 0, 0, 0, 0⟩, (gInB, ((), ((), ((), gInB))))),
    (⟨0, 0, 1, 0, 0, 0⟩, (⟨0, 0, 0, 1, 0, 0⟩, gInB))))))

@[expose] def auCpaPreOutShp (spqrSendCap : Nat) :
    TyLev (.sum (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
      (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
        (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))) :=
  ((auCpaRespShp, auCpaStShp spqrSendCap),
   (auCpaChOutShp spqrSendCap, (auCpaPayShp spqrSendCap, auCpaStShp spqrSendCap)))

@[expose] def auCpaPostOutShp (spqrSendCap : Nat) :
    TyLev (.prod authRespAtomicTy (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  (auCpaRespShp, auCpaStShp spqrSendCap)

@[expose] def checkPostB (spqrSendCap : Nat) (tight : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : CtxLev Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (target : TyLev t) : Bool :=
  match evalCompLev spqrSendCap tight ε c, compGrow 400 c with
  | some shOut, some d => tyLevLeNormB t shOut target && decide (d ≤ 25000)
  | _, _ => false

theorem auCpaStShp_932068_ok :
    tyAllowedB (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA) = true ∧
    tyLevOkB _ (auCpaStShp 932068) = true := ⟨by decide, by decide⟩

theorem auCpaStShp_33334_ok :
    tyAllowedB (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA) = true ∧
    tyLevOkB _ (auCpaStShp 33334) = true := ⟨by decide, by decide⟩

theorem auCpaPayShp_932068_ok :
    tyAllowedB (embedTy cpaPayloadTy) = true ∧
    tyLevOkB _ (auCpaPayShp 932068) = true := ⟨by decide, by decide⟩

theorem auCpaPayShp_33334_ok :
    tyAllowedB (embedTy cpaPayloadTy) = true ∧
    tyLevOkB _ (auCpaPayShp 33334) = true := ⟨by decide, by decide⟩

section ArmDefs
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (aNone bindV caseSumV letV v)

@[expose] def cpaArmInitPrin (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.nat, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))

@[expose] def cpaArmCorrupt (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.nat, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u))

@[expose] def cpaArmGenSpk (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod .nat .nat, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))

@[expose] def cpaArmGenOpk (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod .nat (.prod .nat .nat), (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))

@[expose] def cpaArmSendPre (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
        (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
          (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))) :=
  .bind (.ret (.fst .v1))
    (.bind (.ret (.snd .v2))
      (.bind (liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s =>
           letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           letV (.fst (v s)) fun idx =>
           letV (.fst (.snd (v s))) fun ns =>
           letV (.snd (.snd (v s))) fun fhst =>
           bindV (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
           letV (.fst (v rs)) fun r =>
           caseSumV (v r)
             (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
               (.snd (v rs))))
             (fun p => .ret (.pair (.inr (.pair (.fst (v p))
               (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))
               (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v2) .v0))
        (.caseSum (.fst .v0)
          (.bind (syncRoBothC F.K_cap
              (fixedRoCacheE (.snd (.snd (.snd .v0))))
              (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
              (.snd .v3))
            (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
          (.ret (.inr (.pair (.fst .v0)
            (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1)))))))))

@[expose] def cpaArmSendPost (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [authSendQAtomicTy, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowBindC (t := embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy cpaStTy))
    (liftAuthPrim1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun idx =>
       letV (.fst (.snd (v s))) fun ns =>
       letV (.snd (.snd (v s))) fun fhst =>
       bindV (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
       letV (.fst (v rs)) fun r =>
       caseSumV (v r)
         (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
         (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd .v0))))
        (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

@[expose] def cpaArmRo (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [PB 192, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def cpaArmRoRoot (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (PB 32) (PB 32), (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))

@[expose] def cpaArmRevealDh (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface
      [.unit, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (.ret (.pair aNoneAtomicE .v1))

@[expose] def cpaArmRegister (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface
      [PB 32, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) :=
  shadowArmC (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk))

end ArmDefs

@[expose] def cpaArmCtx {a : Ty pqAtomicSig} (spqrSendCap : Nat) (sa : TyLev a) :
    CtxLev [a, (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA), authQueryAtomicTy] :=
  .cons sa (.cons (auCpaStShp spqrSendCap) (.cons (tyLevZero authQueryAtomicTy) .nil))

end ShapesAndChecks

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits
