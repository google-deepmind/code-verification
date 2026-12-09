/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Shared Reflective `TyCk` Shapes, `CompCapsOK`, `NoDhSecretsAuth`, & Phase Closers (`AuthM5WPrfShapeBase`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides shared reflective shape infrastructure for all 4 Audit-M5 PRF Word-RAM arms
(`ckSend`, `ckRecv`, `mkSend`, `mkRecv`):
1. O(1) `TyCk` state and response shapes (`m5StShp`, `m5CkSendStShp`, `m5MkSendStShp`,
   `m5SlotMetaShp`, `m5SlotStShp`, `m5RespShp := ckRespBoundOf 30000 932100`), with `kernel_rfl`
   normal-form/cap certs and `m5_rdec_encode_len_le` (`≤ 20000000`).
2. Reachability invariants (`M5CkSendReach`, `M5CkRecvReach`, `M5MkSendReach`, `M5MkRecvReach`).
3. Polymorphic `NoDhSecretsAuth` closers over `pqAuthPrimIface` and `pqPrfMkIface`.
4. Polymorphic `dispatchAuthQ` / `ite halted` combinators for `evalCompCk`, `evalCompMk`,
   `CompCapsOK`, `CompCapsOKMk`, and per-arm `gsupp` step soundness.
5. Polymorphic `init_ok`, `handle_ok`, `finish_ok` phase closers producing the exact signatures
   required by `M5CkArmPack` and `M5MkArmPack`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops PB Sig Ty Var pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRT pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ roAvlTy
  roBothAvlTy roRootAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5StateTy
  bKeyTy idealRootCacheTy m5MkSaltCacheTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendStTy
  mkSendStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendShadowStHTy mkSendShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotMetaTy
  slotHaltedAtomE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (m5SlotShadowStHTy)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
  (compQFit_canonPrimReSamp_authDomShortG pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (canonAuthPrimC_compNoDhB
  canonPrfMkC_compNoDhB compNoDhB_reSampC)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (compFitsW_canonAuthPrimReSamp
  gsupp_canonAuthPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange
  ansBridgeReSamp canonAuthPrimC canonAuthPrimR canonPrfMkC canonPrfMkR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (compFitsW_canonMkReSamp
  compQFit_canonMkReSamp gsupp_canonMkReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampFixedVal_bounded
  clampIn1 clampPhase1 needsClamp redQueriesIn_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPrfMkCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 AuMkShortDom BLen
  EnvCkShp EnvCkShift LN ParamAuthSide TyCk UnboundedAuthSide.toParam ValCk auAuthPrimCapG_canon_eq
  auCkRawAns auCkTightRawAns auMkRawAns auMkTightRawAns auPrfMkCapG_canonL auPrfMkCapG_canonR ckM0
  ckM0_bounds envCkCapOk mkM0 mkM0_bounds tyCkBot tyCkCapOk tyCkLeB tyCkNormSt tyCkStepStB
  valCkShift_of_leB valCk_stepSt valCk_weaken_L)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK CompCapsOKGen
  CompCapsOKMk ExprCapsOK envCkCapOk_cons evalCompCk evalCompGen evalCompMk evalExprCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (ansCkBounded_raw ansCkBounded_tight
  ansMkBounded_raw ansMkBounded_tight compCapsOKGen_rename evalCompCk_sound evalCompGen_rename
  evalCompMk_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckQShp_capOk ckRespBoundOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (authQ_valCk ckRespRoBound
  ckRespRoBound_norm ckRespRoBound_stepSt ck_ro_rdec_encode_len_le rdec_encode_len_of_bound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (canonAuCk_shortDom_transfer
  compQFit_mono_q compQFit_of_noQueriesB compQFit_true noQueriesB valCk_mono_lq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkShortDom auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5 (canonAuMk_shortDom_transfer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)

theorem ge6_of_ge64 {w : ℕ} (h : 64 ≤ w) : 6 ≤ w := Nat.le_trans (by decide) h

/-! ## §1. M5 State, Metadata, & Response `TyCk` Shapes -/

@[expose] def m5IasShp :
    TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :=
  let c0 : BLen := .const 0
  let c32 : BLen := .const 32
  let c15k : BLen := .const 14564
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  let g1m : BLen := ⟨1000000, 0, 0, 0, 0, 2⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  (tyCkBot c0 LN.stBase _, (c15k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k,
    (.const 932068, (g1m, (g1m, (g1m, (g1m, (dkShp,
      (c15k, (c15k, (c15k, (c15k, (c15k, (c15k, c15k)))))))))))))))))))))

@[expose] def m5StShp : TyCk (embedTy authM5StateTy) :=
  let c0 : BLen := .const 0
  let c32 : BLen := .const 32
  let c15k : BLen := .const 14564
  let c30k : BLen := .const 30000
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  let g1m : BLen := ⟨1000000, 0, 0, 0, 0, 2⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let sessShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (g200k, (g200k, (g200k,
      ((), ((), ((), (c32, (c32, ((), ())))))))))))
  let initKemShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (c30k, c30k)))
  let recvKemShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordTy) :=
    (LN.stBase, (LN.stBase, (c30k, (c30k, (g200k, c30k)))))
  let soShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentOPKEventTy) :=
    (c15k, (c15k, (g200k, (g200k, (c15k, (g200k, (c30k, (g200k, ()))))))))
  let snoShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sentNoOPKEventTy) :=
    (c15k, (c15k, (g200k, (c15k, (g200k, (c30k, (g200k, ())))))))
  let authStShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) :=
    ((), ((), ((LN.stBase, (LN.stBase, tyCkBot c15k LN.stBase _)),
      (tyCkBot c30k LN.stBase _, (tyCkBot c15k LN.stBase _,
        ((LN.stBase, sessShp), (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
          (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _, ((LN.stBase, soShp),
            ((LN.stBase, snoShp), (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
              ((LN.stBase, (g200k, dkShp)),
                ((LN.stBase, ((g200k, g200k), (c32, c32))), tyCkBot g200k LN.stBase _))))))))))))))))
  let ircShp : TyCk (embedTy idealRootCacheTy) :=
    (LN.stBase, ((tyCkBot c0 LN.stBase _, c15k), (c32, c32)))
  let mkcShp : TyCk (embedTy m5MkSaltCacheTy) :=
    (LN.stBase, ((tyCkBot c0 LN.stBase _, .const 932068), (c15k, (c15k, c15k))))
  ((authStShp, ((LN.stBase, initKemShp), ((LN.stBase, recvKemShp), (LN.stBase, m5IasShp)))),
   (ircShp, mkcShp))

@[expose] def m5RoAvlShp : TyCk roAvlTy :=
  let c32 : BLen := .const 32
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  (LN.stBase, (LN.stBase, ((g200k, (c32, (c32, c32))), (LN.stBase, (LN.stBase, LN.stBase)))))

@[expose] def m5RootAvlShp : TyCk roRootAvlTy :=
  let c32 : BLen := .const 32
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  (LN.stBase, (LN.stBase, (((g200k, g200k), (c32, c32)), (LN.stBase, (LN.stBase, LN.stBase)))))

@[expose] def m5ShShp : TyCk shA :=
  let c15k : BLen := .const 14564
  (LN.stBase, (m5IasShp, (c15k, (c15k, c15k))))

@[expose] def m5CkSendStShp : TyCk ckSendShadowStHTy :=
  let c32 : BLen := .const 32
  ((((), (LN.stBase, (LN.stBase, ((c32, c32), m5StShp)))), (m5RoAvlShp, m5RootAvlShp)), m5ShShp)

@[expose] def m5MkSendStShp : TyCk mkSendShadowStHTy :=
  let c0 : BLen := .const 0
  let slotsShp : TyCk (embedTy
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy) :=
    (LN.stBase, (tyCkBot c0 LN.stBase _, LN.stBase))
  ((((), (LN.stBase, (LN.stBase, (slotsShp, m5StShp)))), (m5RoAvlShp, m5RootAvlShp)), m5ShShp)

@[expose] def m5BKeyShp : TyCk (embedTy bKeyTy) :=
  let c0 : BLen := .const 0
  let c32 : BLen := .const 32
  let c15k : BLen := .const 14564
  ((tyCkBot c0 LN.stBase _, c15k), (c32, c15k))

@[expose] def m5SlotMetaShp : TyCk (embedTy m5SlotMetaTy) :=
  let c32 : BLen := .const 32
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  ((), ((), (m5BKeyShp, ((LN.stBase, g200k), (LN.stBase, (c32, ((LN.stBase, m5BKeyShp), LN.stBase)))))))

@[expose] def m5SlotStShp : TyCk m5SlotShadowStHTy :=
  (((m5StShp, (m5RoAvlShp, m5RootAvlShp)), m5SlotMetaShp), m5ShShp)

/-- Parameterized M5 response shape differing from `ckRespBoundOf 30000 932100` only at the
`aRecvHonest` plaintext bound `ptB`. -/
@[expose] def m5RespShpAt (ptB : BLen) : TyCk authRT :=
  ((), ((.const 30000, .const 30000), (.const 30000, ((.const 30000, .const 30000),
    (tyCkBot (.const 30000) LN.stBase _,
      ((tyCkBot (.const 30000) LN.stBase _, (.const 30000, (.const 932100, .const 932100))),
        ((tyCkBot (.const 30000) LN.stBase _,
          (.const 30000, (.const 30000,
            (tyCkBot (.const 30000) LN.stBase _, (.const 30000, (.const 932100, .const 932100)))))),
          ((), ((tyCkBot (.const 30000) LN.stBase _,
              (.const 30000, (.const 30000, ptB))),
            (tyCkBot (.const 30000) LN.stBase _,
              ((.const 30000, .const 30000), tyCkBot (.const 30000) LN.stBase _)))))))))))

/-- Response shape covering `finishUnifSendHC`'s fake-MAC (`932076 ≤ 932100`) and
`m5SlotRecv*`'s replayed ideal plaintext (`g1m = ⟨1000000, 0, 0, 0, 0, 2⟩`), while keeping
total wire bits `≤ 20000000` for `Lq ≤ 116508`. -/
abbrev m5RespShp : TyCk authRT := m5RespShpAt ⟨1000000, 0, 0, 0, 0, 2⟩

theorem m5RespShp_norm : tyCkNormSt authRT m5RespShp = m5RespShp := by kernel_rfl
theorem m5CkSendStShp_norm : tyCkNormSt ckSendShadowStHTy m5CkSendStShp = m5CkSendStShp := by kernel_rfl
theorem m5CkSendStShp_capOk : tyCkCapOk ckSendShadowStHTy m5CkSendStShp = true := by kernel_rfl
theorem m5MkSendStShp_norm : tyCkNormSt mkSendShadowStHTy m5MkSendStShp = m5MkSendStShp := by kernel_rfl
theorem m5MkSendStShp_capOk : tyCkCapOk mkSendShadowStHTy m5MkSendStShp = true := by kernel_rfl
theorem m5SlotStShp_norm : tyCkNormSt m5SlotShadowStHTy m5SlotStShp = m5SlotStShp := by kernel_rfl
theorem m5SlotStShp_capOk : tyCkCapOk m5SlotShadowStHTy m5SlotStShp = true := by kernel_rfl
theorem m5SlotStShp_stepSt : tyCkStepStB m5SlotShadowStHTy m5SlotStShp m5SlotStShp = true := by kernel_rfl

private theorem valCk_m5RespShpAt_congr {pt1 pt2 : BLen} {M0 Mst H Lq : ℕ}
    {r : authRT.denote}
    (hNot8 : ∀ v8, r ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v8))))))))) :
    ValCk 0 0 0 0 M0 Mst H Lq authRT (m5RespShpAt pt1) r →
    ValCk 0 0 0 0 M0 Mst H Lq authRT (m5RespShpAt pt2) r := by
  rcases r with u0 | v1 | v2 | v3 | v4 | v5 | v6 | u7 | v8 | v9 | v10 | v11
  · exact id
  · exact id
  · exact id
  · exact id
  · exact id
  · exact id
  · exact id
  · exact id
  · exact fun _ => (hNot8 v8 rfl).elim
  · exact id
  · exact id
  · exact id

theorem m5_rdec_encode_len_le {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {M0 Mst H Lq : ℕ} (hLq : Lq ≤ 116508) (hno : NoDhSecretsAuth r)
    (hr : ValCk 0 0 0 0 M0 Mst H Lq authRT m5RespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 20000000 := by
  have hLim : 81 * 30000 + 18 * 932100 + 2000 ≤ 20000000 := by omega
  by_cases h8 : ∃ v8, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v8))))))))
  · rcases h8 with ⟨⟨⟨dk1, dk2, dk3⟩, a1, a2, pt⟩, rfl⟩
    dsimp only [ValCk, m5RespShp, m5RespShpAt, AuthCkSimBase1.ValCkShift, tyCkBot,
      AuthCkSimBase1.baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hr
    have ht1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 8
    have ht2 : Nat.log 2 (8 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
    have ht : (BitCodec.encode (8 : ℕ)).length ≤ 12 := by omega
    have := bytes_encode_length dk1; have := bytes_encode_length dk2
    have := bytes_encode_length dk3; have := bytes_encode_length a1
    have := bytes_encode_length a2; have := bytes_encode_length pt
    change (BitCodec.encode (8 : ℕ) ++
      (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
      BitCodec.encode a1 ++ BitCodec.encode a2 ++ BitCodec.encode pt).length ≤ 20000000
    simp only [List.length_append]; omega
  · have hNot8 : ∀ v8, r ≠ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl v8)))))))) :=
      fun v8 heq => h8 ⟨v8, heq⟩
    have hrCk : ValCk 0 0 0 0 M0 Mst H Lq authRT (ckRespBoundOf 30000 932100) r :=
      valCk_m5RespShpAt_congr (pt1 := ⟨1000000, 0, 0, 0, 0, 2⟩) (pt2 := .const 932100) hNot8 hr
    exact le_trans (rdec_encode_len_of_bound (B_sm := 30000) (B_lg := 932100) q hno hrCk) hLim

/-! ## §2. Reachability Invariants for All 4 Audit-M5 PRF Arms -/

@[expose] def M5ReachOf {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (S : Setup) (b : QueryBudget) (n k : ℕ) (s : σ.denote) : Prop :=
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  k ≤ b.q_total ∧ ValCk 0 0 0 0 (ckM0 b) (k * (4 + 3 * H)) H (n / 9) σ stShp s

abbrev M5CkSendReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : ckSendShadowStHTy.denote) : Prop :=
  M5ReachOf m5CkSendStShp S b n k s

abbrev M5CkRecvReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : m5SlotShadowStHTy.denote) : Prop :=
  M5ReachOf m5SlotStShp S b n k s

abbrev M5MkSendReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : mkSendShadowStHTy.denote) : Prop :=
  M5ReachOf m5MkSendStShp S b n k s

abbrev M5MkRecvReach (S : Setup) (b : QueryBudget) (n k : ℕ) (s : m5SlotShadowStHTy.denote) : Prop :=
  M5ReachOf m5SlotStShp S b n k s

theorem m5ReachOf_mono_qcap {σ : Ty pqAtomicSig} {stShp : TyCk σ} {S : Setup} {b : QueryBudget}
    {q₁ q₂ k : ℕ} {s : σ.denote} (hq : q₁ ≤ q₂) (h : M5ReachOf stShp S b q₁ k s) :
    M5ReachOf stShp S b q₂ k s :=
  ⟨h.1, valCk_mono_lq (Nat.div_le_div_right hq) σ stShp h.2⟩

/-! ## §3. Polymorphic `NoDhSecretsAuth` Closers -/

theorem authPTag_cod_noDh (g : AuthPTag) : containsDhSecretsB g.cod = false := by
  rcases g with t | t <;> cases t <;> rfl

theorem prfMk_cod_noDh (g : pqPrfMkIface.Tag) : containsDhSecretsB (pqPrfMkIface.cod g) = false := by
  rcases g with t | _
  · exact authPTag_cod_noDh t
  · rfl

theorem authQT_noDh {S : Setup} : containsDhSecretsB (authCodec S).Q = false := rfl
theorem m5CkSendSt_noDh : containsDhSecretsB ckSendShadowStHTy = false := by kernel_rfl
theorem m5MkSendSt_noDh : containsDhSecretsB mkSendShadowStHTy = false := by kernel_rfl
theorem m5SlotSt_noDh : containsDhSecretsB m5SlotShadowStHTy = false := by kernel_rfl

theorem m5Ck_handle_noDhSecrets {S : Setup} {σ : Ty pqAtomicSig} (w : ℕ) (hw : 0 < w)
    (hσ : containsDhSecretsB σ = false)
    (c : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hB : compNoDhB c = true)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : σ.denote) (q : (authCodec S).Q.denote) (v : (authCodec S).R.denote × σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths c)) (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ hσ s,
     avoidsDhSecrets_of_not_contains _ (authQT_noDh (S := S)) q, trivial⟩
  have hB' : compNoDhB (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths c)) = true := by
    rw [compNoDhB_reSampC, canonAuthPrimC_compNoDhB]; exact hB
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    (fun g => authPTag_cod_noDh g) A _ (.cons s (.cons q .nil)) hEnv hB' v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

theorem m5Mk_handle_noDhSecrets {S : Setup} {σ : Ty pqAtomicSig} (w : ℕ) (hw : 0 < w)
    (hσ : containsDhSecretsB σ = false)
    (c : Comp pqAtomicOps pqPrfMkIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hB : compNoDhB c = true)
    (A : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw)))
    (s : σ.denote) (q : (authCodec S).Q.denote) (v : (authCodec S).R.denote × σ.denote)
    (hv : v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) A
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths c)) (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqPrfMkIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ hσ s,
     avoidsDhSecrets_of_not_contains _ (authQT_noDh (S := S)) q, trivial⟩
  have hB' : compNoDhB (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths c)) = true := by
    rw [compNoDhB_reSampC, canonPrfMkC_compNoDhB]; exact hB
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    (fun g => prfMk_cod_noDh g) A _ (.cons s (.cons q .nil)) hEnv hB' v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-! ## §4. Polymorphic `evalCompGen`, `CompCapsOKGen`, & `dispatchAuthQ` Combinators -/

/-- Per-arm reflective step certificate over `evalCompCk` (for any state type `σ` and shape `stShp`). -/
@[expose] def M5ArmStepCertCk {σ : Ty pqAtomicSig} (stShp : TyCk σ) {S : Setup}
    {a : Ty pqAtomicSig} (sa : TyCk a)
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: [σ, (authCodec S).Q]) (.prod authRT σ)) : Prop :=
  ∃ o, evalCompCk 932068 false false (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm = some o ∧
    tyCkStepStB authRT o.1 m5RespShp = true ∧
    tyCkStepStB σ o.2 stShp = true

/-- Per-arm reflective step certificate over `evalCompMk` (for any state type `σ` and shape `stShp`). -/
@[expose] def M5ArmStepCertMk {σ : Ty pqAtomicSig} (stShp : TyCk σ) {S : Setup}
    {a : Ty pqAtomicSig} (sa : TyCk a)
    (arm : Comp pqAtomicOps pqPrfMkIface (a :: [σ, (authCodec S).Q]) (.prod authRT σ)) : Prop :=
  ∃ o, evalCompMk 932068 false false (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm = some o ∧
    tyCkStepStB authRT o.1 m5RespShp = true ∧
    tyCkStepStB σ o.2 stShp = true

theorem evalCompGen_caseSum_isSome {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig} {sh : EnvCkShp Γ}
    {e : Expr pqAtomicOps Γ (.sum a b)} {sa : TyCk a} {sb : TyCk b}
    {l : Comp pqAtomicOps I (a :: Γ) out} {r : Comp pqAtomicOps I (b :: Γ) out}
    (he : evalExprCk false false sh e = some (sa, sb))
    (hl : (evalCompGen sOut qOut qChk false (.cons sa sh) l).isSome = true)
    (hr : (evalCompGen sOut qOut qChk false (.cons sb sh) r).isSome = true) :
    (evalCompGen sOut qOut qChk false sh (.caseSum e l r)).isSome = true := by
  dsimp only [evalCompGen]
  rw [he]
  cases h1 : evalCompGen sOut qOut qChk false (.cons sa sh) l with
  | none => rw [h1] at hl; nomatch hl
  | some _ =>
      cases h2 : evalCompGen sOut qOut qChk false (.cons sb sh) r with
      | none => rw [h2] at hr; nomatch hr
      | some _ => simp only [h1, h2]; rfl

private theorem isSome_wk_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {Γ Δ : List (Ty pqAtomicSig)} {a out : Ty pqAtomicSig} {sa : TyCk a}
    {shΓ : EnvCkShp Γ} {shΔ : EnvCkShp Δ}
    {ξ : ∀ {x}, Var Γ x → Var Δ x}
    {c : Comp pqAtomicOps I (a :: Γ) out}
    (hc : (evalCompGen sOut qOut qChk false (.cons sa shΓ) c).isSome = true)
    (hξ : ∀ {x} (v : Var Γ x), shΔ.get (ξ v) = shΓ.get v) :
    (evalCompGen sOut qOut qChk false (.cons sa shΔ)
      (compRename (fun {t} (v : Var (a :: Γ) t) =>
        match v with | .zero => .zero | .succ v' => .succ (ξ v')) c)).isSome = true := by
  rwa [evalCompGen_rename c _ (.cons sa shΓ) (.cons sa shΔ)
    (fun v => by cases v with | zero => rfl | succ v' => exact hξ v')]

theorem evalCompGen_dispatchAuthQ_isSome {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (sh : EnvCkShp Γ) (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {s1 s2 : TyCk .nat} {s3 : TyCk (.prod .nat .nat)} {s4 : TyCk (.prod .nat (.prod .nat .nat))}
    {s5 s6 : TyCk authSendQAtomicTy} {s7 s8 : TyCk authRecvQAtomicTy}
    {s9 : TyCk (PB 192)} {s10 : TyCk (.prod (PB 32) (PB 32))} {s11 : TyCk .unit} {s12 : TyCk (PB 32)}
    (hq : evalExprCk false false sh qE =
      some (s1, (s2, (s3, (s4, (s5, (s6, (s7, (s8, (s9, (s10, (s11, s12))))))))))))
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (h1 : (evalCompGen sOut qOut qChk false (.cons s1 sh) a1).isSome = true)
    (h2 : (evalCompGen sOut qOut qChk false (.cons s2 sh) a2).isSome = true)
    (h3 : (evalCompGen sOut qOut qChk false (.cons s3 sh) a3).isSome = true)
    (h4 : (evalCompGen sOut qOut qChk false (.cons s4 sh) a4).isSome = true)
    (h5 : (evalCompGen sOut qOut qChk false (.cons s5 sh) a5).isSome = true)
    (h6 : (evalCompGen sOut qOut qChk false (.cons s6 sh) a6).isSome = true)
    (h7 : (evalCompGen sOut qOut qChk false (.cons s7 sh) a7).isSome = true)
    (h8 : (evalCompGen sOut qOut qChk false (.cons s8 sh) a8).isSome = true)
    (h9 : (evalCompGen sOut qOut qChk false (.cons s9 sh) a9).isSome = true)
    (h10 : (evalCompGen sOut qOut qChk false (.cons s10 sh) a10).isSome = true)
    (h11 : (evalCompGen sOut qOut qChk false (.cons s11 sh) a11).isSome = true)
    (h12 : (evalCompGen sOut qOut qChk false (.cons s12 sh) a12).isSome = true) :
    (evalCompGen sOut qOut qChk false sh
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).isSome = true := by
  unfold dispatchAuthQ
  refine evalCompGen_caseSum_isSome hq h1 ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h2; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h3; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h4; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h5; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h6; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h7; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h8; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h9; intro _ _; rfl) ?_
  refine evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h10; intro _ _; rfl) ?_
  exact evalCompGen_caseSum_isSome rfl (by apply isSome_wk_gen h11; intro _ _; rfl)
    (by apply isSome_wk_gen h12; intro _ _; rfl)

theorem evalCompGen_ite_isSome {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s)}
    {qOut : (g : I.Tag) → TyCk (I.cod g)}
    {qChk : (g : I.Tag) → TyCk (I.dom g) → Bool}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} {sh : EnvCkShp Γ}
    {bE : Expr pqAtomicOps Γ .bool} {ct cf : Comp pqAtomicOps I Γ out}
    (hb : (evalExprCk false false sh bE).isSome = true)
    (ht : (evalCompGen sOut qOut qChk false sh ct).isSome = true)
    (hf : (evalCompGen sOut qOut qChk false sh cf).isSome = true) :
    (evalCompGen sOut qOut qChk false sh (.ite bE ct cf)).isSome = true := by
  dsimp only [evalCompGen]
  cases h0 : evalExprCk false false sh bE with
  | none => rw [h0] at hb; nomatch hb
  | some _ =>
      cases h1 : evalCompGen sOut qOut qChk false sh ct with
      | none => rw [h1] at ht; nomatch ht
      | some _ =>
          cases h2 : evalCompGen sOut qOut qChk false sh cf with
          | none => rw [h2] at hf; nomatch hf
          | some _ => rfl

theorem compCapsOKGen_dispatchAuthQ_iff {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {sCap : I.smp.Samp → Prop} {M0 H : ℕ} {σ : Ty pqAtomicSig} {Γ0 : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig}
    {a1 a2 : Comp pqAtomicOps I (.nat :: σ :: authQueryAtomicTy :: Γ0) out}
    {a3 : Comp pqAtomicOps I (.prod .nat .nat :: σ :: authQueryAtomicTy :: Γ0) out}
    {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: σ :: authQueryAtomicTy :: Γ0) out}
    {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out}
    {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out}
    {a9 : Comp pqAtomicOps I (PB 192 :: σ :: authQueryAtomicTy :: Γ0) out}
    {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: σ :: authQueryAtomicTy :: Γ0) out}
    {a11 : Comp pqAtomicOps I (.unit :: σ :: authQueryAtomicTy :: Γ0) out}
    {a12 : Comp pqAtomicOps I (PB 32 :: σ :: authQueryAtomicTy :: Γ0) out} :
    CompCapsOKGen sCap M0 H
        (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ↔
      (CompCapsOKGen sCap M0 H a1 ∧ CompCapsOKGen sCap M0 H a2 ∧ CompCapsOKGen sCap M0 H a3 ∧
       CompCapsOKGen sCap M0 H a4 ∧ CompCapsOKGen sCap M0 H a5 ∧ CompCapsOKGen sCap M0 H a6 ∧
       CompCapsOKGen sCap M0 H a7 ∧ CompCapsOKGen sCap M0 H a8 ∧ CompCapsOKGen sCap M0 H a9 ∧
       CompCapsOKGen sCap M0 H a10 ∧ CompCapsOKGen sCap M0 H a11 ∧ CompCapsOKGen sCap M0 H a12) := by
  simp only [dispatchAuthQ, Expr.v0, CompCapsOKGen, ExprCapsOK, compCapsOKGen_rename, true_and]

private theorem wireEval_compRename_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      simp only [compRename, wireEval, ihc ξ ρ ρ' hρ]; congr 1; ext x
      refine ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, hρ]
  | ite b c d ihc ihd =>
      simp [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some x =>
          refine ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
          cases v <;> simp [liftRen, hρ]
  | caseSum e l r ihl ihr =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl x =>
          refine ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
          cases v <;> simp [liftRen, hρ]
      | inr y =>
          refine ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') fun v => ?_
          cases v <;> simp [liftRen, hρ]
  | sample s e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | query g e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
      simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]; congr 1; ext x
      refine ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, hρ]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1; ext x
      refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
      cases v <;> simp [liftRen, hρ]
  | consumeFirstM K l p mk ihp =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1
      · ext x; refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
        cases v <;> simp [liftRen, hρ]
      · ext x; refine exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => ?_
        cases v <;> simp [liftRen, hρ]
  | foldM K l z f ihf =>
      simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
      congr 1; ext x acc
      refine ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) fun v => ?_
      cases v with
      | zero => rfl
      | succ v => cases v <;> simp [liftRen, hρ]

private theorem wireEval_compRename3_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a b c out : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I [a, b, c] out)
    (ξ : ∀ {u}, Var [a, b, c] u → Var Δ u) (ρ' : Env Δ) :
    wireEval (compRename ξ arm) ρ' =
      wireEval arm (.cons (ρ'.get (ξ .zero))
        (.cons (ρ'.get (ξ (.succ .zero))) (.cons (ρ'.get (ξ (.succ (.succ .zero)))) .nil))) :=
  wireEval_compRename_gen arm ξ _ ρ' fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => nomatch v

private theorem wireEval_caseSum_v1_inl_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a c d out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps I (a :: d :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps I (c :: d :: .sum a c :: Γ) out)
    (y : d.denote) (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseSum (.var (.succ .zero)) l r) (.cons y (.cons (Sum.inl x) ρ)) =
      wireEval l (.cons x (.cons y (.cons (Sum.inl x) ρ))) := rfl

private theorem wireEval_caseSum_v1_inr_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a c d out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps I (a :: d :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps I (c :: d :: .sum a c :: Γ) out)
    (y : d.denote) (x : c.denote) (ρ : Env Γ) :
    wireEval (.caseSum (.var (.succ .zero)) l r) (.cons y (.cons (Sum.inr x) ρ)) =
      wireEval r (.cons x (.cons y (.cons (Sum.inr x) ρ))) := rfl

private theorem wireEval_caseSum_v0_inl_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a c out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps I (a :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps I (c :: .sum a c :: Γ) out)
    (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseSum .v0 l r) (.cons (Sum.inl x) ρ) =
      wireEval l (.cons x (.cons (Sum.inl x) ρ)) := rfl

private theorem wireEval_caseSum_v0_inr_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a c out : Ty pqAtomicSig}
    (l : Comp pqAtomicOps I (a :: .sum a c :: Γ) out)
    (r : Comp pqAtomicOps I (c :: .sum a c :: Γ) out)
    (x : c.denote) (ρ : Env Γ) :
    wireEval (.caseSum .v0 l r) (.cons (Sum.inr x) ρ) =
      wireEval r (.cons x (.cons (Sum.inr x) ρ)) := rfl

/-- Generic per-arm `gsupp` elimination over `dispatchAuthQ`, polymorphic in interface `I`,
answer predicate `A`, state type `σ`, and per-arm certificate `Cert`. -/
theorem gsupp_dispatchAuthQ_step_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {sCap : I.smp.Samp → Prop} {M0 Mst H L1 L2 L3 L4 Lq : ℕ}
    {S : Setup} {σ : Ty pqAtomicSig}
    {Cert : ∀ {a : Ty pqAtomicSig}, TyCk a →
      Comp pqAtomicOps I (a :: [σ, authQueryAtomicTy]) (.prod authRT σ) → Prop}
    {P : (Ty.prod authRT σ).denote → Prop}
    (s : σ.denote) (t : AuthQuery S)
    (hq : ValCk L1 L2 L3 L4 M0 Mst H Lq authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t))
    (a1 a2 : Comp pqAtomicOps I (.nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a9 : Comp pqAtomicOps I (PB 192 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a11 : Comp pqAtomicOps I (.unit :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a12 : Comp pqAtomicOps I (PB 32 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (c1 : Cert (ckQShp S).1 a1) (c2 : Cert (ckQShp S).2.1 a2)
    (c3 : Cert (ckQShp S).2.2.1 a3) (c4 : Cert (ckQShp S).2.2.2.1 a4)
    (c5 : Cert (ckQShp S).2.2.2.2.1 a5) (c6 : Cert (ckQShp S).2.2.2.2.2.1 a6)
    (c7 : Cert (ckQShp S).2.2.2.2.2.2.1 a7) (c8 : Cert (ckQShp S).2.2.2.2.2.2.2.1 a8)
    (c9 : Cert (ckQShp S).2.2.2.2.2.2.2.2.1 a9) (c10 : Cert (ckQShp S).2.2.2.2.2.2.2.2.2.1 a10)
    (c11 : Cert (ckQShp S).2.2.2.2.2.2.2.2.2.2.1 a11) (c12 : Cert (ckQShp S).2.2.2.2.2.2.2.2.2.2.2 a12)
    (hcD : CompCapsOKGen sCap M0 H
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    (hLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
      {arm : Comp pqAtomicOps I (a :: [σ, authQueryAtomicTy]) (.prod authRT σ)},
      Cert sa arm → tyCkCapOk a sa = true → CompCapsOKGen sCap M0 H arm →
      ∀ (x : a.denote), ValCk L1 L2 L3 L4 M0 Mst H Lq a sa x →
      ∀ u ∈ gsupp I A (wireEval arm (.cons x (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil)))), P u) :
    ∀ u ∈ gsupp I A
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))), P u := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ :=
    (compCapsOKGen_dispatchAuthQ_iff (sCap := sCap)).mp hcD
  have hcQ := ckQShp_capOk S
  obtain ⟨o1, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o2, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o3, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o4, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o5, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o6, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o7, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o8, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o9, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o10, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o11, o12⟩ := Bool.and_eq_true_iff.1 hcQ
  intro u hu
  cases t with
  | initPrin _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inl_gen] at hu; exact hLeaf c1 o1 k1 _ hq u hu
  | corruptIK _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen, wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c2 o2 k2 _ hq u hu
  | genSPK _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 1 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c3 o3 k3 _ hq u hu
  | genOPK _ _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 2 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c4 o4 k4 _ hq u hu
  | sendOPK _ _ _ _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 3 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c5 o5 k5 _ hq u hu
  | sendNoOPK _ _ _ _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 4 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c6 o6 k6 _ hq u hu
  | recvOPK _ _ _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 5 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c7 o7 k7 _ hq u hu
  | recvNoOPK _ _ _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 6 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c8 o8 k8 _ hq u hu
  | roQuery _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 7 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c9 o9 k9 _ hq u hu
  | roRootQuery _ _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 8 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c10 o10 k10 _ hq u hu
  | revealDhSecrets =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 9 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hLeaf c11 o11 k11 _ hq u hu
  | registerKey _ =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 10 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_compRename3_gen] at hu
      exact hLeaf c12 o12 k12 _ hq u hu

/-- Generic RO-arm (`authQueryKind t = 1`) `gsupp` elimination over `dispatchAuthQ`. -/
theorem gsupp_dispatchAuthQ_ro_step_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {sCap : I.smp.Samp → Prop} {M0 Mst H L1 L2 L3 L4 Lq : ℕ}
    {S : Setup} {σ : Ty pqAtomicSig}
    {Cert : ∀ {a : Ty pqAtomicSig}, TyCk a →
      Comp pqAtomicOps I (a :: [σ, authQueryAtomicTy]) (.prod authRT σ) → Prop}
    {P : (Ty.prod authRT σ).denote → Prop}
    (s : σ.denote) (t : AuthQuery S) (hk1 : authQueryKind t = 1)
    (hq : ValCk L1 L2 L3 L4 M0 Mst H Lq authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t))
    (a1 a2 : Comp pqAtomicOps I (.nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a9 : Comp pqAtomicOps I (PB 192 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a11 : Comp pqAtomicOps I (.unit :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a12 : Comp pqAtomicOps I (PB 32 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (r9 : Cert (ckQShp S).2.2.2.2.2.2.2.2.1 a9)
    (r10 : Cert (ckQShp S).2.2.2.2.2.2.2.2.2.1 a10)
    (hcD : CompCapsOKGen sCap M0 H
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    (hRoLeaf : ∀ {a : Ty pqAtomicSig} {sa : TyCk a}
      {arm : Comp pqAtomicOps I (a :: [σ, authQueryAtomicTy]) (.prod authRT σ)},
      Cert sa arm → tyCkCapOk a sa = true → CompCapsOKGen sCap M0 H arm →
      ∀ (x : a.denote), ValCk L1 L2 L3 L4 M0 Mst H Lq a sa x →
      ∀ u ∈ gsupp I A (wireEval arm (.cons x (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil)))), P u) :
    ∀ u ∈ gsupp I A
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons (t := authQueryAtomicTy) ((authCodec S).qenc t) .nil))), P u := by
  obtain ⟨_, _, _, _, _, _, _, _, k9, k10, _, _⟩ :=
    (compCapsOKGen_dispatchAuthQ_iff (sCap := sCap)).mp hcD
  have hcQ := ckQShp_capOk S
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨_, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o9, hcQ⟩ := Bool.and_eq_true_iff.1 hcQ
  obtain ⟨o10, _⟩ := Bool.and_eq_true_iff.1 hcQ
  intro u hu
  cases t with
  | roQuery sec =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 7 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hRoLeaf r9 o9 k9 sec hq u hu
  | roRootQuery rk dh =>
      unfold dispatchAuthQ at hu; dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hu
      rw [wireEval_caseSum_v1_inr_gen] at hu; iterate 8 rw [wireEval_caseSum_v0_inr_gen] at hu
      rw [wireEval_caseSum_v0_inl_gen, wireEval_compRename3_gen] at hu
      exact hRoLeaf r10 o10 k10 (rk, dh) hq u hu
  | _ => simp [authQueryKind] at hk1

/-! ## §5. Polymorphic Phase Closers (`M5CkArmPack` & `M5MkArmPack` Shapes) -/

theorem auCkShortDom0_imp (g : AuthPTag) (x : g.dom.denote) (h : AuCkShortDom0 g x) :
    AuCkShortDom g x := by
  rcases g with t | t <;> cases t <;> exact h

private theorem valCk_cast_shp {L1 L2 L3 L4 M0 Mst H Lq : ℕ} (t : Ty pqAtomicSig)
    {s1 s2 : TyCk t} (h : s1 = s2) {v : t.denote}
    (hv : ValCk L1 L2 L3 L4 M0 Mst H Lq t s1 v) :
    ValCk L1 L2 L3 L4 M0 Mst H Lq t s2 v :=
  h ▸ hv

private theorem tyCkStepStB_cast_shp (t : Ty pqAtomicSig) (o : TyCk t) {s1 s2 : TyCk t}
    (h : s1 = s2) (hs : tyCkStepStB t o s2 = true) :
    tyCkStepStB t o s1 = true :=
  h.symm ▸ hs

private theorem headroom_at_qcap {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ b.q_total) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := k * (4 + 3 * H)
    let Lq := q_cap / 9
    let B_bytes := 4000000 + 8 * Lq
    let B_nat := 4000000 + 8 * ckM0 b + 4 * Mst + 4 * H + 8 * Lq
    WidenRoom w B_bytes ∧
    WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧
    Fits w B_nat ∧
    (∀ m, m ≤ B_nat → Nat.log 2 m < 192) := by
  intro H Mst Lq B_bytes B_nat
  obtain ⟨hWR0, hWA, hOp0, hB0, hN0, hlog192_0⟩ := hs.headroom
  have hLq : Lq ≤ n / 9 := Nat.div_le_div_right hqn
  have hBb : B_bytes ≤ 4000000 + 8 * (n / 9) := by dsimp only [B_bytes]; omega
  have hDb : B_bytes / 32 ≤ (4000000 + 8 * (n / 9)) / 32 := Nat.div_le_div_right hBb
  have hMstLe : Mst ≤ b.q_total * (4 + 3 * H) := Nat.mul_le_mul_right (4 + 3 * H) hk
  have hBn : B_nat ≤ 4000000 + 8 * ckM0 b + 4 * (b.q_total * (4 + 3 * H)) + 4 * H + 8 * (n / 9) := by
    dsimp only [B_nat] at *; omega
  exact ⟨hWR0.mono hBb, hWA,
    fits_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hDb 6)) 2)) hOp0,
    fits_mono (by omega) hB0,
    fits_mono hBn hN0,
    fun m hm => hlog192_0 m (le_trans hm hBn)⟩

private theorem headroom64_at_qcap {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k ≤ b.q_total) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := k * (4 + 3 * H)
    let Lq := q_cap / 9
    let B_bytes := 4000000 + 8 * Lq
    let B_nat := 4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * Lq
    WidenRoom w (B_bytes + 64) ∧
    WidenRoom w (authAnsCap / 9) ∧
    Fits w (opFitsK * w * (16 * (B_bytes / 32 + 6) + 2)) ∧
    Fits w (9 * B_bytes + 513) ∧
    Fits w B_nat ∧
    (∀ m, m ≤ B_nat → Nat.log 2 m < 192) := by
  intro H Mst Lq B_bytes B_nat
  obtain ⟨hWR0, hWA, hOp0, hB0, hN0, hlog192_0⟩ := hs.headroom64
  have hLq : Lq ≤ n / 9 := Nat.div_le_div_right hqn
  have hBb : B_bytes ≤ 4000000 + 8 * (n / 9) := by dsimp only [B_bytes]; omega
  have hDb : B_bytes / 32 ≤ (4000000 + 8 * (n / 9)) / 32 := Nat.div_le_div_right hBb
  have hMstLe : Mst ≤ b.q_total * (4 + 3 * H) := Nat.mul_le_mul_right (4 + 3 * H) hk
  have hBn : B_nat ≤ 4000000 + 8 * mkM0 b + 4 * (b.q_total * (4 + 3 * H)) + 4 * H + 8 * (n / 9) := by
    dsimp only [B_nat] at *; omega
  exact ⟨hWR0.mono (by omega), hWA,
    fits_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hDb 6)) 2)) hOp0,
    fits_mono (by omega) hB0,
    fits_mono hBn hN0,
    fun m hm => hlog192_0 m (le_trans hm hBn)⟩

private theorem wireEval_clampPhase1_pair_gen {σ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32)] (.prod .unit σ))
    (x : Bytes × Bytes) :
    wireEval (clampPhase1 c) (.cons (t := .prod (PB 32) (PB 32)) x .nil) =
      wireEval c (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x) .nil) := by
  simp only [clampPhase1, needsClamp, Bool.or_self, ↓reduceIte, wireEval]
  rw [pure_bind, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE_eval]
  exact wireEval_compRename_gen c renClamp1
    (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x) .nil)
    (.cons (t := .prod (PB 32) (PB 32)) (clampFixedVal (.prod (PB 32) (PB 32)) x)
      (.cons (t := .prod (PB 32) (PB 32)) x .nil))
    fun v => by cases v with | zero => rfl | succ v' => cases v'

/-- Generic `init_ok` closer for `M5CkArmPack` (`ckSend` and `ckRecv`). -/
theorem m5Ck_init_ok_of_certs {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n)
    (P : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (stShp : TyCk P.σ)
    (hInR : RedQueriesIn (AuthPTagInRange tightWidths) P)
    (hNoQ : noQueriesB (reSampC (pqBaseSampFn w (pos64 hsU.1.1))
      (canonAuthPrimC tightWidths (clampPhase1 P.init))) = true)
    (hCapsRaw : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) P.init)
    (hCapsClamp : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (clampPhase1 P.init))
    (hEvalRaw : ∃ o, evalCompCk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (.const 32, .const 32) .nil) P.init = some o ∧
      tyCkLeB P.σ o.2 stShp = true)
    (hEvalClamp : (evalCompCk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
      (clampPhase1 P.init)).isSome = true)
    (x : Bytes × Bytes) (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 := pos64 hsU.1.1
    let initC := (reSampR (pqBaseSampFn w hw0) (canonAuthPrimR tightWidths (clampIn1 P))).init
    compFitsW w sEnc (auCkAns w hw0) initC (.cons x .nil) ∧
    (∀ (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop),
      compQFit A Q initC (.cons x .nil)) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval initC (.cons x .nil)),
      M5ReachOf stShp S b n 0 v.2) := by
  intro hw0 initC
  have hs := UnboundedAuthSide.toParam hsU
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInRC : QueriesIn (AuthPTagInRange tightWidths) (clampPhase1 P.init) :=
    (redQueriesIn_clampIn1 _ _ hInR).init
  refine ⟨?_, fun A Q => compQFit_of_noQueriesB A Q initC hNoQ (.cons x .nil), fun v hv => ?_⟩
  · obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := hs.headroom
    obtain ⟨h32, _⟩ := ckM0_bounds hs
    rcases heval : evalCompCk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
        (clampPhase1 P.init) with _ | out
    · rw [heval] at hEvalClamp; nomatch hEvalClamp
    have henc : (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ authNIO n := hx
    rw [List.length_append, bytes_encode_length, bytes_encode_length] at henc
    have hnIO : authNIO n ≤ 1048576 + n := by
      unfold authNIO; exact max_le (by omega) (Nat.le_add_right _ _)
    have hEnv : EnvCkShift 0 0 0 0 (ckM0 b)
        (b.q_total * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
        (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (n / 9) 0
        (.cons (t := .prod (PB 32) (PB 32)) (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
        (.cons (t := .prod (PB 32) (PB 32)) x .nil) :=
      ⟨⟨by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.eval]; omega,
        by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.eval]; omega⟩, trivial⟩
    have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
      hOp hB hN hlog192 (clampPhase1 P.init) _ _ (fun _ => rfl) (Nat.zero_le _)
      (by kernel_rfl) hCapsClamp heval hEnv
    exact compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun t => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap t))
      hWR (fun t => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      (clampPhase1 P.init) hInRC (.cons x .nil)
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw
  · obtain ⟨_, _, hOp, hB, hN0, hlog192⟩ := headroom_at_qcap hs (Nat.zero_le n) (Nat.zero_le b.q_total)
    obtain ⟨h32, _⟩ := ckM0_bounds hs
    have hv0 := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun t => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap t))
      (clampPhase1 P.init) hInRC (.cons x .nil) hv
    let x' := clampFixedVal (.prod (PB 32) (PB 32)) x
    have hwe := wireEval_clampPhase1_pair_gen P.init x
    rw [hwe] at hv0
    obtain ⟨out, heval, hle⟩ := hEvalRaw
    have ⟨hxb1, hxb2⟩ := clampFixedVal_bounded (.prod (PB 32) (PB 32)) x
    have hxb1' : x'.1.length ≤ 32 := hxb1
    have hxb2' : x'.2.length ≤ 32 := hxb2
    have hEnv0 : EnvCkShift 0 0 0 0 (ckM0 b)
        (0 * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
        (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (0 / 9) 0
        (.cons (t := .prod (PB 32) (PB 32)) (.const 32, .const 32) .nil)
        (.cons (t := .prod (PB 32) (PB 32)) x' .nil) :=
      ⟨⟨by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.const, BLen.eval]; omega,
        by dsimp only [AuthCkSimBase1.ValCkShift, ValCk, BLen.const, BLen.eval]; omega⟩, trivial⟩
    have hsnd0 := (evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
      hOp hB hN0 hlog192 P.init _ _ (fun _ => rfl) (Nat.zero_le _) rfl hCapsRaw heval hEnv0).2.2 v hv0
    exact m5ReachOf_mono_qcap (Nat.zero_le n)
      ⟨Nat.zero_le _, valCkShift_of_leB P.σ out.2 stShp hle hsnd0.2⟩

set_option linter.style.haveILetI false in
/-- Generic `finish_ok` closer for `M5CkArmPack` (`ckSend` and `ckRecv`). -/
theorem m5Ck_finish_ok_of_certs {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStCap : tyCkCapOk σ stShp = true)
    (finC : Comp pqAtomicOps pqAuthPrimIface [σ, .bool] .bool)
    (hInR : QueriesIn (AuthPTagInRange tightWidths) finC)
    (hCaps : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) finC)
    (hLoose : (evalCompCk 932068 false false (.cons stShp (.cons () .nil)) finC).isSome = true)
    (hTight : (evalCompCk 30000 true false (.cons stShp (.cons () .nil)) finC).isSome = true)
    {s : σ.denote} (hR : M5ReachOf stShp S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [σ, .bool] := .cons s (.cons bv .nil)
    let c' := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths finC)
    compFitsW w sEnc (auCkAns w hw0) c' ρ ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c' ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom c' ρ := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ c'
  have hs := UnboundedAuthSide.toParam hsU
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  let Mst := c * (4 + 3 * H)
  obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := headroom_at_qcap hs le_rfl hR.1
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hEnv : EnvCkShift 0 0 0 0 (ckM0 b) Mst H (n / 9) 0
      (.cons stShp (.cons (t := .bool) () .nil)) ρ := ⟨hR.2, trivial, trivial⟩
  have hEnvCap : envCkCapOk (.cons stShp (.cons (t := .bool) () .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, rfl⟩
  rcases heL : evalCompCk 932068 false false (.cons stShp (.cons () .nil)) finC with _ | outL
  · rw [heL] at hLoose; nomatch hLoose
  have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN hlog192 finC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heL hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hn20 : n ≤ 2 ^ 20 := hsU.2.2.1
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      hWR (fun g => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      finC hInR ρ (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    ?_, ?_⟩
  · have hLq : n / 9 ≤ 131072 := by omega
    exact compQFit_canonPrimReSamp_authDomShortG tightWidths hw0
      (auAuthPrimCapG authAnsCap) (auAuthPrimCapG authAnsCap)
      (fun g _ => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      (2 ^ 17) (2 ^ 17) (2 ^ 17) finC hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : n / 9 ≤ 117000 := by omega
    rcases heT : evalCompCk 30000 true false (.cons stShp (.cons () .nil)) finC with _ | outT
    · rw [heT] at hTight; nomatch hTight
    have hqfT := (evalCompCk_sound (Nat.le_of_ble_eq_true rfl) ansCkBounded_tight (Nat.zero_le _) h32 hs.avlH_le
      hOp hB hN hlog192 finC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heT hEnv).2.1
    exact compQFit_mono_q _ auCkShortDom0_imp _ ρ
      (canonAuCk_shortDom_transfer hw0 finC hInR ρ
        (compQFit_mono_q auCkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT))

set_option linter.style.haveILetI false in
/-- Generic `handle_ok` closer for `M5CkArmPack`, taking an abstract per-step `gsupp` bound on
`hdlC` (so it covers BOTH bare `dispatchAuthQ` for `ckSend` AND `.ite halted ...` for `ckRecv`). -/
theorem m5Ck_handle_ok_of_certs {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStNorm : tyCkNormSt σ stShp = stShp) (hStCap : tyCkCapOk σ stShp = true)
    (hNoDhTy : containsDhSecretsB σ = false)
    (hdlC : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hInR : QueriesIn (AuthPTagInRange tightWidths) hdlC)
    (hNoDhC : compNoDhB hdlC = true)
    (hCaps : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) hdlC)
    (hLoose : (evalCompCk 932068 false false (.cons stShp (.cons (ckQShp S) .nil)) hdlC).isSome = true)
    (hTight : (evalCompCk 30000 true false (.cons stShp (.cons (ckQShp S) .nil)) hdlC).isSome = true)
    {s : σ.denote} (hR : M5ReachOf stShp S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hStepOut :
      let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
      let Mst := c * (4 + 3 * H)
      ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
      ValCk L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
      EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) 0 (.cons stShp (.cons (ckQShp S) .nil))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) →
      ∀ v ∈ gsupp pqAuthPrimIface auCkRawAns
        (wireEval hdlC (.cons s (.cons ((authCodec S).qenc t) .nil))),
        ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
        ValCk 0 0 0 0 (ckM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp v.2 ∧
        (authQueryKind t = 1 →
          ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1)) :
    let hw0 := pos64 hsU.1.1
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let ρ : Env [σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    let c' := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths hdlC)
    compFitsW w sEnc (auCkAns w hw0) c' ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval c' ρ),
      NoDhSecretsAuth v.1 ∧ M5ReachOf stShp S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auCkAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c' ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw0 g x y)
      AuCkShortDom c' ρ := by
  intro hw0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; intro ρ c'
  have hs := UnboundedAuthSide.toParam hsU
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  let Mst := c * (4 + 3 * H)
  obtain ⟨hWR, hWA, hOp, hB, hN, hlog192⟩ := headroom_at_qcap hs le_rfl (Nat.le_of_lt hc)
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  obtain ⟨L1, L2, L3, L4, hLsum, hqVal⟩ := authQ_valCk (Mst := Mst) hs t ht
  have hsVal : ValCk L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) σ stShp s :=
    valCk_cast_shp σ hStNorm
      (valCk_weaken_L (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) σ stShp
        (valCk_cast_shp σ hStNorm.symm hR.2))
  have hEnv : EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) 0
      (.cons stShp (.cons (ckQShp S) .nil)) ρ := ⟨hsVal, hqVal, trivial⟩
  have hEnvCap : envCkCapOk (.cons stShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  rcases heL : evalCompCk 932068 false false (.cons stShp (.cons (ckQShp S) .nil)) hdlC with _ | outL
  · rw [heL] at hLoose; nomatch hLoose
  have ⟨hfw, hqf, _⟩ := evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
    hOp hB hN hlog192 hdlC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heL hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqAuthPrimIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hsub := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
    hdlC hInR ρ
  have hn20 : n ≤ 2 ^ 20 := hsU.2.2.1
  refine ⟨compFitsW_canonAuthPrimReSamp (pqBaseSampFn w hw0) hfs tightWidths
      (auAuthPrimCapG authAnsCap) (fun g => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      hWR (fun g => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      hdlC hInR ρ (compQFit_mono_q auCkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun v hv => ?_, ?_, ?_⟩
  · have hv0 := hsub hv
    have hno := m5Ck_handle_noDhSecrets w hw0 hNoDhTy hdlC hNoDhC _ s ((authCodec S).qenc t) v hv
    obtain ⟨hrCk, hsCk, hRoCk⟩ := hStepOut L1 L2 L3 L4 hLsum hqVal hEnv v hv0
    exact ⟨hno, ⟨by omega, hsCk⟩, m5_rdec_encode_len_le t (by omega) hno hrCk,
      fun hk1 => ck_ro_rdec_encode_len_le t hno (hRoCk hk1)⟩
  · have hLq : n / 9 ≤ 131072 := by omega
    exact compQFit_canonPrimReSamp_authDomShortG tightWidths hw0
      (auAuthPrimCapG authAnsCap) (auAuthPrimCapG authAnsCap)
      (fun g _ => le_of_eq (auAuthPrimCapG_canon_eq tightWidths authAnsCap g))
      (2 ^ 17) (2 ^ 17) (2 ^ 17) hdlC hInR ρ
      (compQFit_mono_q auCkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : n / 9 ≤ 117000 := by omega
    rcases heT : evalCompCk 30000 true false (.cons stShp (.cons (ckQShp S) .nil)) hdlC with _ | outT
    · rw [heT] at hTight; nomatch hTight
    have hqfT := (evalCompCk_sound (Nat.le_of_ble_eq_true rfl) ansCkBounded_tight hLsum h32 hs.avlH_le
      hOp hB hN hlog192 hdlC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heT hEnv).2.1
    exact compQFit_mono_q _ auCkShortDom0_imp _ ρ
      (canonAuCk_shortDom_transfer hw0 hdlC hInR ρ
        (compQFit_mono_q auCkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT))

/-- Generic `init_ok` closer for `M5MkArmPack` (`mkSend` and `mkRecv`). -/
theorem m5Mk_init_ok_of_certs {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hsU : UnboundedAuthSide S b w n)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (initC : Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit σ))
    (hInR : QueriesIn (PrfMkTagInRange tightWidths) initC)
    (hNoQ : noQueriesB (reSampC (pqBaseSampFn w (pos64 hsU.1.1))
      (canonPrfMkC tightWidths initC)) = true)
    (hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) initC)
    (hEval : ∃ o, evalCompMk 932068 false false (.cons (t := .unit) () .nil) initC = some o ∧
      tyCkLeB σ o.2 stShp = true)
    (u : Unit) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    let c' := reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths initC)
    compFitsW w sEnc (auMkAns w hw0) c' (.cons u .nil) ∧
    (∀ (A : AnsPred (auMkJ w hw6)) (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop),
      compQFit A Q c' (.cons u .nil)) ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval c' (.cons u .nil)),
      M5ReachOf stShp S b n 0 v.2) := by
  intro hw0 hw6 c'
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨hWR64, hWA, hOp, hB, hN0, hlog192⟩ := headroom64_at_qcap hs le_rfl (Nat.zero_le b.q_total)
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  obtain ⟨out, heval, hle⟩ := hEval
  have hEnv0 : EnvCkShift 0 0 0 0 (mkM0 b)
      (0 * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap))
      (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (n / 9) 0
      (.cons (t := .unit) () .nil) (.cons (t := .unit) u .nil) := ⟨trivial, trivial⟩
  have ⟨hfw, hqf, hgs⟩ := evalCompMk_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
    le_rfl ansMkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN0 hlog192 initC _ _ (fun _ => rfl) (Nat.zero_le _) rfl hCaps heval hEnv0
  have hfs : ∀ sm u', support (pqBaseSampFn w hw0 sm u') ⊆ support (pqPrfMkIface.smp.samp sm u') :=
    fun sm u' => (pqBaseSampFn_support_eq w hw0 sm u').subset
  refine ⟨compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
      (auPrfMkCapG authAnsCap) (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
      (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
      hWR64 (fun t => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      initC hInR (.cons u .nil) (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun A Q => compQFit_of_noQueriesB A Q c' hNoQ (.cons u .nil),
    fun v hv => ?_⟩
  have hv0 := gsupp_canonMkReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auPrfMkCapG authAnsCap) (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
    (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
    initC hInR (.cons u .nil) hv
  exact ⟨Nat.zero_le _, valCkShift_of_leB σ out.2 stShp hle (hgs v hv0).2⟩

set_option linter.style.haveILetI false in
/-- Generic `finish_ok` closer for `M5MkArmPack` (`mkSend` and `mkRecv`). -/
theorem m5Mk_finish_ok_of_certs {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStCap : tyCkCapOk σ stShp = true)
    (finC : Comp pqAtomicOps pqPrfMkIface [σ, .bool] .bool)
    (hInR : QueriesIn (PrfMkTagInRange tightWidths) finC)
    (hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) finC)
    (hLoose : (evalCompMk 932068 false false (.cons stShp (.cons () .nil)) finC).isSome = true)
    (hTight : (evalCompMk 30000 true false (.cons stShp (.cons () .nil)) finC).isSome = true)
    {s : σ.denote} (hR : M5ReachOf stShp S b n c s) (bv : Bool) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [σ, .bool] := .cons s (.cons bv .nil)
    let c' := reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths finC)
    compFitsW w sEnc (auMkAns w hw0) c' ρ ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c' ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom c' ρ := by
  intro hw0 hw6; letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec; intro ρ c'
  have hs := UnboundedAuthSide.toParam hsU
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  let Mst := c * (4 + 3 * H)
  obtain ⟨hWR64, hWA, hOp, hB, hN, hlog192⟩ := headroom64_at_qcap hs le_rfl hR.1
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hEnv : EnvCkShift 0 0 0 0 (mkM0 b) Mst H (n / 9) 0
      (.cons stShp (.cons (t := .bool) () .nil)) ρ := ⟨hR.2, trivial, trivial⟩
  have hEnvCap : envCkCapOk (.cons stShp (.cons (t := .bool) () .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, rfl⟩
  rcases heL : evalCompMk 932068 false false (.cons stShp (.cons () .nil)) finC with _ | outL
  · rw [heL] at hLoose; nomatch hLoose
  have ⟨hfw, hqf, _⟩ := evalCompMk_sound le_rfl ansMkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp hB hN hlog192 finC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heL hEnv
  have hfs : ∀ sm u', support (pqBaseSampFn w hw0 sm u') ⊆ support (pqPrfMkIface.smp.samp sm u') :=
    fun sm u' => (pqBaseSampFn_support_eq w hw0 sm u').subset
  have hn20 : n ≤ 2 ^ 20 := hsU.2.2.1
  refine ⟨compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
      (auPrfMkCapG authAnsCap) (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
      (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
      hWR64 (fun t => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      finC hInR ρ (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    ?_, ?_⟩
  · have hLq : n / 9 ≤ 131072 := by omega
    exact compQFit_canonMkReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0) tightWidths
      (auPrfMkCapG authAnsCap) (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
      (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
      finC hInR ρ
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : n / 9 ≤ 117000 := by omega
    rcases heT : evalCompMk 30000 true false (.cons stShp (.cons () .nil)) finC with _ | outT
    · rw [heT] at hTight; nomatch hTight
    have hqfT := (evalCompMk_sound (Nat.le_of_ble_eq_true rfl) ansMkBounded_tight (Nat.zero_le _) h32 hs.avlH_le
      hOp hB hN hlog192 finC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heT hEnv).2.1
    exact canonAuMk_shortDom_transfer hw6 finC hInR ρ
      (compQFit_mono_q auMkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)

set_option linter.style.haveILetI false in
/-- Generic `handle_ok` closer for `M5MkArmPack` (`mkSend` and `mkRecv`). -/
theorem m5Mk_handle_ok_of_certs {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStNorm : tyCkNormSt σ stShp = stShp) (hStCap : tyCkCapOk σ stShp = true)
    (hNoDhTy : containsDhSecretsB σ = false)
    (hdlC : Comp pqAtomicOps pqPrfMkIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hInR : QueriesIn (PrfMkTagInRange tightWidths) hdlC)
    (hNoDhC : compNoDhB hdlC = true)
    (hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) hdlC)
    (hLoose : (evalCompMk 932068 false false (.cons stShp (.cons (ckQShp S) .nil)) hdlC).isSome = true)
    (hTight : (evalCompMk 30000 true false (.cons stShp (.cons (ckQShp S) .nil)) hdlC).isSome = true)
    {s : σ.denote} (hR : M5ReachOf stShp S b n c s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hStepOut :
      let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
      let Mst := c * (4 + 3 * H)
      ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
      ValCk L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
      EnvCkShift L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) 0 (.cons stShp (.cons (ckQShp S) .nil))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) →
      ∀ v ∈ gsupp pqPrfMkIface auMkRawAns
        (wireEval hdlC (.cons s (.cons ((authCodec S).qenc t) .nil))),
        ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
        ValCk 0 0 0 0 (mkM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp v.2 ∧
        (authQueryKind t = 1 →
          ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1)) :
    let hw0 := pos64 hsU.1.1
    let hw6 := ge6_of_ge64 hsU.1.1
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ : Env [σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    let c' := reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths hdlC)
    compFitsW w sEnc (auMkAns w hw0) c' ρ ∧
    (∀ v ∈ gsupp (auMkJ w hw6) (auMkAns w hw0) (wireEval c' ρ),
      NoDhSecretsAuth v.1 ∧ M5ReachOf stShp S b n (c + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)) ∧
    compQFit (auMkAns w hw0) (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c' ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw6))
        (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
      AuMkShortDom c' ρ := by
  intro hw0 hw6; letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec; intro ρ c'
  have hs := UnboundedAuthSide.toParam hsU
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
  let Mst := c * (4 + 3 * H)
  obtain ⟨hWR64, hWA, hOp, hB, hN, hlog192⟩ := headroom64_at_qcap hs le_rfl (Nat.le_of_lt hc)
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  obtain ⟨L1, L2, L3, L4, hLsum, hqVal⟩ := authQ_valCk (Mst := Mst) hs t ht
  have hsVal : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) σ stShp s :=
    valCk_cast_shp σ hStNorm
      (valCk_weaken_L (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) σ stShp
        (valCk_cast_shp σ hStNorm.symm hR.2))
  have hEnv : EnvCkShift L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) 0
      (.cons stShp (.cons (ckQShp S) .nil)) ρ := ⟨hsVal, hqVal, trivial⟩
  have hEnvCap : envCkCapOk (.cons stShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  rcases heL : evalCompMk 932068 false false (.cons stShp (.cons (ckQShp S) .nil)) hdlC with _ | outL
  · rw [heL] at hLoose; nomatch hLoose
  have ⟨hfw, hqf, _⟩ := evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
    hOp hB hN hlog192 hdlC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heL hEnv
  have hfs : ∀ sm u', support (pqBaseSampFn w hw0 sm u') ⊆ support (pqPrfMkIface.smp.samp sm u') :=
    fun sm u' => (pqBaseSampFn_support_eq w hw0 sm u').subset
  have hsub := gsupp_canonMkReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auPrfMkCapG authAnsCap) (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
    (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s')) hdlC hInR ρ
  have hn20 : n ≤ 2 ^ 20 := hsU.2.2.1
  refine ⟨compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
      (auPrfMkCapG authAnsCap) (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      hWR64 (fun g => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (Nat.le_of_ble_eq_true rfl) _)))
      hdlC hInR ρ (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun v hv => ?_, ?_, ?_⟩
  · have hv0 := hsub hv
    have hno := m5Mk_handle_noDhSecrets w hw0 hNoDhTy hdlC hNoDhC _ s ((authCodec S).qenc t) v hv
    obtain ⟨hrCk, hsCk, hRoCk⟩ := hStepOut L1 L2 L3 L4 hLsum hqVal hEnv v hv0
    exact ⟨hno, ⟨by omega, hsCk⟩, m5_rdec_encode_len_le t (by omega) hno hrCk,
      fun hk1 => ck_ro_rdec_encode_len_le t hno (hRoCk hk1)⟩
  · have hLq : n / 9 ≤ 131072 := by omega
    exact compQFit_canonMkReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0) tightWidths
      (auPrfMkCapG authAnsCap) (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      hdlC hInR ρ
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : n / 9 ≤ 117000 := by omega
    rcases heT : evalCompMk 30000 true false (.cons stShp (.cons (ckQShp S) .nil)) hdlC with _ | outT
    · rw [heT] at hTight; nomatch hTight
    have hqfT := (evalCompMk_sound (Nat.le_of_ble_eq_true rfl) ansMkBounded_tight hLsum h32 hs.avlH_le
      hOp hB hN hlog192 hdlC _ ρ (fun _ => rfl) (Nat.zero_le _) hEnvCap hCaps heT hEnv).2.1
    exact canonAuMk_shortDom_transfer hw6 hdlC hInR ρ
      (compQFit_mono_q auMkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)

/-! ## §6. Per-Arm `gsupp` Leaf Soundness Helpers (`dispatchAuthQ` & `ite halted`) -/

/-- Discharges `hStepOut` for a `dispatchAuthQ` handler over `pqAuthPrimIface` from 12 per-arm
`M5ArmStepCertCk` certs plus the 2 RO-arm `ckRespRoBound` certs. -/
theorem m5Ck_stepOut_of_dispatch {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStNorm : tyCkNormSt σ stShp = stShp) (hStCap : tyCkCapOk σ stShp = true)
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a9 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a12 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (c1 : M5ArmStepCertCk stShp (S := S) (ckQShp S).1 a1)
    (c2 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.1 a2)
    (c3 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.1 a3)
    (c4 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.1 a4)
    (c5 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.1 a5)
    (c6 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.1 a6)
    (c7 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.1 a7)
    (c8 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.1 a8)
    (c9 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1 a9)
    (c10 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1 a10)
    (c11 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.2.1 a11)
    (c12 : M5ArmStepCertCk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.2.2 a12)
    (r9 : ∃ o, evalCompCk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.1 (.cons stShp (.cons (ckQShp S) .nil))) a9 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (r10 : ∃ o, evalCompCk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons (ckQShp S) .nil))) a10 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (hCaps : CompCapsOK (ckM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    {s : σ.denote} (t : AuthQuery S) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := c * (4 + 3 * H)
    ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
    ValCk L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
    EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) 0 (.cons stShp (.cons (ckQShp S) .nil))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) →
    ∀ v ∈ gsupp pqAuthPrimIface auCkRawAns
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
      ValCk 0 0 0 0 (ckM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp v.2 ∧
      (authQueryKind t = 1 →
        ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1) := by
  intro H Mst L1 L2 L3 L4 hLsum hqVal hEnv v hv
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨_, _, hOp, hB, hN, hlog192⟩ := headroom_at_qcap hs le_rfl (Nat.le_of_lt hc)
  obtain ⟨h32, _⟩ := ckM0_bounds hs
  have hEnvCap : envCkCapOk (.cons stShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  have h12 := gsupp_dispatchAuthQ_step_gen
    (Cert := fun sa arm => M5ArmStepCertCk stShp sa arm)
    (P := fun u => ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp u.1 ∧
      ValCk 0 0 0 0 (ckM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp u.2)
    s t hqVal a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hCaps
    (fun {a sa arm} ⟨o, ho, hsr, hss⟩ hca hcapA x hx u hu => by
      have huShp := (evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun _ => rfl) (Nat.zero_le _) (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      have hrCk : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp u.1 :=
        valCk_cast_shp authRT m5RespShp_norm
          (valCk_stepSt hLsum authRT o.1 m5RespShp
            (tyCkStepStB_cast_shp authRT o.1 m5RespShp_norm hsr) huShp.1)
      have hsCk0 : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) σ stShp u.2 :=
        valCk_cast_shp σ hStNorm
          (valCk_stepSt hLsum σ o.2 stShp
            (tyCkStepStB_cast_shp σ o.2 hStNorm hss) huShp.2)
      have hMstEq : Mst + (4 + 3 * H) = (c + 1) * (4 + 3 * H) := by dsimp [Mst]; ring
      exact ⟨hrCk, hMstEq ▸ hsCk0⟩) v hv
  refine ⟨h12.1, h12.2, fun hk1 => ?_⟩
  exact gsupp_dispatchAuthQ_ro_step_gen
    (Cert := fun sa arm => ∃ o, evalCompCk 932068 false false
      (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    s t hk1 hqVal a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 r9 r10 hCaps
    (fun {a sa arm} ⟨o, ho, hle⟩ hca hcapA x hx u hu => by
      have hvA := (evalCompCk_sound le_rfl ansCkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun _ => rfl) (Nat.zero_le _) (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      exact valCk_cast_shp authRT ckRespRoBound_norm
        (valCk_stepSt hLsum authRT ckRespRoBound ckRespRoBound ckRespRoBound_stepSt
          (valCkShift_of_leB authRT o.1 ckRespRoBound hle hvA.1))) v hv

/-- Discharges `hStepOut` for a `dispatchAuthQ` handler over `pqPrfMkIface` from 12 per-arm
`M5ArmStepCertMk` certs plus the 2 RO-arm `ckRespRoBound` certs. -/
theorem m5Mk_stepOut_of_dispatch {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hsU : UnboundedAuthSide S b w n) (hc : c < b.q_total)
    {σ : Ty pqAtomicSig} (stShp : TyCk σ)
    (hStNorm : tyCkNormSt σ stShp = stShp) (hStCap : tyCkCapOk σ stShp = true)
    (a1 a2 : Comp pqAtomicOps pqPrfMkIface (.nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a3 : Comp pqAtomicOps pqPrfMkIface (.prod .nat .nat :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a4 : Comp pqAtomicOps pqPrfMkIface (.prod .nat (.prod .nat .nat) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a5 a6 : Comp pqAtomicOps pqPrfMkIface (authSendQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a7 a8 : Comp pqAtomicOps pqPrfMkIface (authRecvQAtomicTy :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a9 : Comp pqAtomicOps pqPrfMkIface (PB 192 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a10 : Comp pqAtomicOps pqPrfMkIface (.prod (PB 32) (PB 32) :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a11 : Comp pqAtomicOps pqPrfMkIface (.unit :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (a12 : Comp pqAtomicOps pqPrfMkIface (PB 32 :: [σ, authQueryAtomicTy]) (.prod authRT σ))
    (c1 : M5ArmStepCertMk stShp (S := S) (ckQShp S).1 a1)
    (c2 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.1 a2)
    (c3 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.1 a3)
    (c4 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.1 a4)
    (c5 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.1 a5)
    (c6 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.1 a6)
    (c7 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.1 a7)
    (c8 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.1 a8)
    (c9 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.1 a9)
    (c10 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.1 a10)
    (c11 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.2.1 a11)
    (c12 : M5ArmStepCertMk stShp (S := S) (ckQShp S).2.2.2.2.2.2.2.2.2.2.2 a12)
    (r9 : ∃ o, evalCompMk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.1 (.cons stShp (.cons (ckQShp S) .nil))) a9 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (r10 : ∃ o, evalCompMk 932068 false false
      (.cons (ckQShp S).2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons (ckQShp S) .nil))) a10 = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    (hCaps : CompCapsOKMk (mkM0 b) (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap)
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
    {s : σ.denote} (t : AuthQuery S) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := c * (4 + 3 * H)
    ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
    ValCk L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
    EnvCkShift L1 L2 L3 L4 (mkM0 b) Mst H (n / 9) 0 (.cons stShp (.cons (ckQShp S) .nil))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) →
    ∀ v ∈ gsupp pqPrfMkIface auMkRawAns
      (wireEval (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
      ValCk 0 0 0 0 (mkM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp v.2 ∧
      (authQueryKind t = 1 →
        ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1) := by
  intro H Mst L1 L2 L3 L4 hLsum hqVal hEnv v hv
  have hs := UnboundedAuthSide.toParam hsU
  obtain ⟨_, _, hOp, hB, hN, hlog192⟩ := headroom64_at_qcap hs le_rfl (Nat.le_of_lt hc)
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hEnvCap : envCkCapOk (.cons stShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨hStCap, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  have h12 := gsupp_dispatchAuthQ_step_gen
    (Cert := fun sa arm => M5ArmStepCertMk stShp sa arm)
    (P := fun u => ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp u.1 ∧
      ValCk 0 0 0 0 (mkM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) σ stShp u.2)
    s t hqVal a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hCaps
    (fun {a sa arm} ⟨o, ho, hsr, hss⟩ hca hcapA x hx u hu => by
      have huShp := (evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun _ => rfl) (Nat.zero_le _) (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      have hrCk : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp u.1 :=
        valCk_cast_shp authRT m5RespShp_norm
          (valCk_stepSt hLsum authRT o.1 m5RespShp
            (tyCkStepStB_cast_shp authRT o.1 m5RespShp_norm hsr) huShp.1)
      have hsCk0 : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (n / 9) σ stShp u.2 :=
        valCk_cast_shp σ hStNorm
          (valCk_stepSt hLsum σ o.2 stShp
            (tyCkStepStB_cast_shp σ o.2 hStNorm hss) huShp.2)
      have hMstEq : Mst + (4 + 3 * H) = (c + 1) * (4 + 3 * H) := by dsimp [Mst]; ring
      exact ⟨hrCk, hMstEq ▸ hsCk0⟩) v hv
  refine ⟨h12.1, h12.2, fun hk1 => ?_⟩
  exact gsupp_dispatchAuthQ_ro_step_gen
    (Cert := fun sa arm => ∃ o, evalCompMk 932068 false false
      (.cons sa (.cons stShp (.cons (ckQShp S) .nil))) arm = some o ∧
      tyCkLeB authRT o.1 ckRespRoBound = true)
    s t hk1 hqVal a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 r9 r10 hCaps
    (fun {a sa arm} ⟨o, ho, hle⟩ hca hcapA x hx u hu => by
      have hvA := (evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
        hOp hB hN hlog192 arm _ (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun _ => rfl) (Nat.zero_le _) (envCkCapOk_cons hca hEnvCap) hcapA ho ⟨hx, hEnv⟩).2.2 u hu
      exact valCk_cast_shp authRT ckRespRoBound_norm
        (valCk_stepSt hLsum authRT ckRespRoBound ckRespRoBound ckRespRoBound_stepSt
          (valCkShift_of_leB authRT o.1 ckRespRoBound hle hvA.1))) v hv

/-- Wraps `hStepOut` across the outer `.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) body`
used by `ckRecv` and `mkRecv`. -/
theorem m5Slot_stepOut_ite_halted {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {S : Setup} {b : QueryBudget} {n c : ℕ}
    (body : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    {s : m5SlotShadowStHTy.denote} (t : AuthQuery S)
    (hBody :
      let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
      let Mst := c * (4 + 3 * H)
      ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
      ValCk L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
      EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) 0 (.cons m5SlotStShp (.cons (ckQShp S) .nil))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) →
      ∀ v ∈ gsupp I A (wireEval body (.cons s (.cons ((authCodec S).qenc t) .nil))),
        ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
        ValCk 0 0 0 0 (ckM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) m5SlotShadowStHTy m5SlotStShp v.2 ∧
        (authQueryKind t = 1 →
          ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1)) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    let Mst := c * (4 + 3 * H)
    ∀ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ n / 9 →
    ValCk L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) authQueryAtomicTy (ckQShp S) ((authCodec S).qenc t) →
    EnvCkShift L1 L2 L3 L4 (ckM0 b) Mst H (n / 9) 0 (.cons m5SlotStShp (.cons (ckQShp S) .nil))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) →
    ∀ v ∈ gsupp I A
      (wireEval (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) body)
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT m5RespShp v.1 ∧
      ValCk 0 0 0 0 (ckM0 b) ((c + 1) * (4 + 3 * H)) H (n / 9) m5SlotShadowStHTy m5SlotStShp v.2 ∧
      (authQueryKind t = 1 →
        ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) authRT ckRespRoBound v.1) := by
  intro H Mst L1 L2 L3 L4 hLsum hqVal hEnv v hv
  dsimp only [wireEval] at hv
  split_ifs at hv with hHalt
  · have hvEq := mem_gsupp_pure hv
    subst hvEq
    have hsCk0 : ValCk 0 0 0 0 (ckM0 b) (Mst + (4 + 3 * H)) H (n / 9) m5SlotShadowStHTy m5SlotStShp s :=
      valCk_cast_shp m5SlotShadowStHTy m5SlotStShp_norm
        (valCk_stepSt hLsum m5SlotShadowStHTy m5SlotStShp m5SlotStShp
          (tyCkStepStB_cast_shp m5SlotShadowStHTy m5SlotStShp m5SlotStShp_norm m5SlotStShp_stepSt)
          hEnv.1)
    have hMstEq : Mst + (4 + 3 * H) = (c + 1) * (4 + 3 * H) := by dsimp [Mst]; ring
    exact ⟨trivial, hMstEq ▸ hsCk0, fun _ => trivial⟩
  · exact hBody L1 L2 L3 L4 hLsum hqVal hEnv v hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase
