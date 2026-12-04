/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Per-Tag `LenGuard` Native Query Compiler (`PqQuerySerG`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Generalizes `Native.PqQuerySer.nativeQueryCode`
and `KernelSimCompile.pqECNatReSamp` from a uniform `cap : Nat` to a per-tag answer-length cap
`capG : I.Tag → Nat`:

1. **`queryPrimOKN_on_tag` (§1):**
   In `QueryGN.codeQueryN` for a fixed tag `g : I.Tag`, the answer-guard block `guardC` is
   invoked *only* on queries `(g, x)`. Taking a tag-local guard predicate `A_g : AnsPred I` that
   agrees with `A : AnsPred I` at tag `g` (`∀ x y, A_g g x y ↔ A g x y`) lets `pqLenGuardBlk (capG g)`
   guard `(g, x)` while keeping the single global answer predicate `A = B.nativeAnsAG capG` across
   the entire computation.
2. **`nativeQueryCodeG` & `pqECNatReSampG` (§2):**
   Transfers `QueryW`, `QueryL 1145`, `QueryR 3`, `XQ_le`, `ExtWC`, `ExtLC`, `ExtRC 7`, `sampX = 6`,
   and `QueryCodeOKArgOn` / `QueryCodeOKOn` directly from `PqIfaceQuerySer.nativeQueryCode`
   pointwise at each tag `g`.
3. **Concrete `pqAuthSigAndDdhIface` per-tag cap `auSigDdhCapG nIO` (§3):**
   Sets `capG (.inr (.inr ())) = 8` on 1-bit `Bool` DDH answers and `capG _ = 4 * nIO` on all other
   tags. Since `(layEnc sEnc .bool y).length = 1` for every `y : Bool`, `8 ≤ 4 * nIO` implies
   `pqAuthSigDdhAnsBridge.nativeAnsAG (auSigDdhCapG nIO) = pqAuthSigDdhAnsBridge.nativeAnsA (4 * nIO)`
   extensionally (`auSigDdh_nativeAnsAG_eq`), closing `RedGenOK1 35` (`RAMMacros.none`) on
   `canonAuSigR` and `canonAuGdhR` at `pqAuthSigDdhAnsBridge.nativeAnsA (4 * nIO)` while bounding
   each offline `.roQuery` DDH query in `≤ 3,705,000` steps (`> 35×` inside `stepCostBudgetRAM`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits
  ShortAnsAt wordsFor packBits writeWords)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction PTag pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Bytes PrimQuery Setup QueryBudget primSpec sigAndDdhSpec prfMsgKeysSpec
  prfHmacSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfMkIface
  pqPrfHmacIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH)
open Computational.Proofs.WordRAM.RamLib.Run (runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryOK queryIn)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp FrameDiscipline
  wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT fits_mono)
open Computational.Proofs.WordRAM.Compile.Prims (execs straight_spec loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKGAt AGuardOK)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC compReq_le_compSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR asmExtCodeC
  asmExtWC asmExtLC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_ok
  concreteCompMapCfmCode_W concreteCompMapCfmCode_L concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 qSeg1_exec qSeg1_safe qSeg1_length
  TailPre TailPost envHead envHead_cons qEnc aEnc guardRun_queryThen mem_gsupp_query framePre_head
  wordsAt_writeWords writeWords_below unpackWords_writeWords_take runIn_none_of_block
  queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N codeQueryN codeQueryN_length
  queryTailN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35'
  atomicSampCodeR_W atomicSampCodeR_R)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB pqAuthEMF pqAuthEMF_extR
  pqAuthEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (gen_of_asmOpsOn redOps2B redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfMkAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfMkQuerySer pqPrfHmacQuerySer)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain
  lawful_primSigDdh_domain lawful_primPrfMsgKeys_domain lawful_primPrfHmac_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrimOKCOn QueryCodeOKArgOn QueriesArgIn RedQueriesArgIn RedQueriesArgIn2 CanonWidths CanonAuthPTag CanonAuthSigDdhTag CanonPrfMkArg CanonPrfHmacTag decode_encode_of_retract ansBridgeReSamp querySerReSamp pqAuthPrimWireSecW pqAuthPrimW_ofQ_toQ pqAuthSigDdhWireSecW pqAuthSigDdhW_ofQ_toQ pqPrfMkWireSecW pqPrfMkW_ofQ_toQ pqPrfHmacWireSecW pqPrfHmacW_ofQ_toQ canonAuthPrimR canonAuthPrimR2 canonAuthPrimR_queriesIn canonAuthPrimR2_queriesIn canonAuthSigDdhR canonAuthSigDdhR_queriesIn canonPrfMkR canonPrfMkR_queriesArgIn canonPrfHmacR canonPrfHmacR_queriesIn gen_of_asmOps_argOn queriesArgIn_reSampC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuSigR canonAuGdhR
  canonAuShcrR2 canonAuCkR canonAuMkR canonAuCpaR2 canonAuHmR redOpsB_reSampR redOps2B_reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1s2H_pqAuthMFOpB a1g2H_pqAuthMFOpB
  shcrAH_pqAuthMFOpB ckH_pqAuthMFOpB mkH_pqAuthMFOpB cpaH_pqAuthMFOpB hmH_pqAuthMFOpB
  redOpsB_canonAuthPrimR_pqAuthMFOpB redOps2B_canonAuthPrimR2_pqAuthMFOpB
  redOpsB_canonAuthSigDdhR_pqAuthMFOpB redOpsB_canonPrfMkR_pqAuthMFOpB
  redOpsB_canonPrfHmacR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqPrimAnsBudget pqChalAnsBudget)

/-! ## 1. Tag-local guard generalization of `CanonComp.queryPrimOKN_on` -/

section TagLocalGuard

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}

/-- **Tag-local guard `queryPrimOKN_on`:** delegates to `CanonComp.queryPrimOKN_on_tag`. -/
theorem queryPrimOKN_on_tag {A A_g : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (Q : (I.dom g).denote → Prop) (hAg : ∀ x y, A_g g x y ↔ A g x y)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKCOn (O := O) Q w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  CanonComp.queryPrimOKN_on_tag (O := O) (A := A) (A_g := A_g) hw g Q hAg hlS hlG hlD hKS2 hKD
    hS hOut hdec hG hD hsplitN hL hmG hmD

end TagLocalGuard

/-! ## 2. Per-tag `nativeAnsAG`, `nativeQueryCodeG`, and `pqECNatReSampG` -/

section PerTagQuerySer

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Per-tag native answer-bit cap predicate: at tag `g`, the answer's `layEnc` bit length is at
most `capG g`. -/
@[expose] def nativeAnsAG (B : PqIfaceAnsBridge I W) (capG : I.Tag → Nat) : AnsPred I :=
  fun g _ y => (layEnc sEnc (B.codLay g) y).length ≤ capG g

/-- Native `QueryCode I` assembled with per-tag `pqLenGuardBlk (capG g)` and per-tag runtime bound
`Lx = |encode (B.toQ g x)| + capG g`. Pointwise at each tag `g`, all four fields equal
`(Sr.nativeQueryCode hw (capG g))` definitionally (`rfl`). -/
@[expose] def nativeQueryCodeG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) : QueryCode I where
  gQ g := (Sr.nativeQueryCode hw (capG g)).gQ g
  lQ g := (Sr.nativeQueryCode hw (capG g)).lQ g
  rQ g := (Sr.nativeQueryCode hw (capG g)).rQ g
  XQ g := (Sr.nativeQueryCode hw (capG g)).XQ g

theorem queryWG {B : PqIfaceAnsBridge I W} {w N : Nat} (Sr : PqIfaceQuerySer B w)
    {capG : I.Tag → Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) (hcap : ∀ g, capG g ≤ N) :
    QueryW N (nativeQueryCodeG Sr hw capG) where
  primW g := (Sr.queryW hw h8 hwN (hcap g)).primW g

theorem queryLG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) :
    QueryL 1145 (nativeQueryCodeG Sr hw capG) where
  len_le g := (Sr.queryL hw (capG g)).len_le g

theorem queryRG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) :
    QueryR 3 (nativeQueryCodeG Sr hw capG) where
  req_le g := (Sr.queryR hw (capG g)).req_le g

theorem XQ_bits_leG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (nativeQueryCodeG Sr hw capG).XQ g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * capG g + w + 14300 :=
  Sr.XQ_bits_le hw (capG g) g x

theorem XQ_slope_leG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    (hw : 0 < w) (capG : I.Tag → Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (nativeQueryCodeG Sr hw capG).XQ g x ≤
      25872 * ((I.dom g).wordEnc w x).length * w + 68 * capG g + w + 3693000 :=
  Sr.XQ_slope_le hw (capG g) g x

/-- Per-tag argument-relativized `PrimOKCOn` for `nativeQueryCodeG Sr hw capG`. -/
theorem pqQuerySer_primOKCOnG {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    {O : Ops pqAtomicSig} {capG : I.Tag → Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Q : (I.dom g).denote → Prop)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Q x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKCOn (O := O) Q w M sEnc (nativeAnsAG B capG)
      ((nativeQueryCodeG Sr hw capG).gQ g)
      ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have h0 : PrimOKCOn (O := O) Q w M sEnc (nativeAnsAG B capG)
      (codeQueryN (Sr.serCode g) (pqLenGuardBlk (capG g)) (B.desCode w hw g) (Sr.serLen g) 5)
      (Sr.serLen g + 5 + B.desLen w hw g + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g
        2 * Sr.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w (capG g) + 12) :=
    queryPrimOKN_on_tag (O := O) (A := nativeAnsAG B capG) (A_g := B.nativeAnsA (capG g))
      (L := fun x => (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g)
      (Lsuf := fun _ => capG g)
      (KeepD := (· = regFp))
      (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
      hw g Q (fun _ _ => Iff.rfl) (Sr.serCode_length g) (pqLenGuardBlk_length (capG g))
      (B.desCode_length w hw g) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => Sr.serFOK hw g M p o hb hblk)
      (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩)
      hdec
      (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
      (fun p o hb hblk => B.desFOKN_of_fits hw g M p o hb hblk)
      (fun x y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
      (fun x y hy => by
        rw [hsplit g x y, List.length_append]
        exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)
  exact h0.mono_time fun x => by
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode]
    rw [hencQ x]

/-- Generic native re-sampled macro-free `ExtCodeC` bundle with per-tag `capG`. -/
@[expose] def pqECNatReSampG {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat) :
    ExtCodeC pqAtomicOps (reSampI I f) :=
  asmExtCodeC (atomicSampCodeR w hw hI) (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    concreteCompMapCfmCode

theorem pqECNatReSampG_sampX {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat)
    (s : (reSampI I f).smp.Samp) (x : ((reSampI I f).smp.sDom s).denote) :
    (pqECNatReSampG w hw f hI Sr capG).sampX s x = 6 := by
  change (atomicSampCodeR w hw hI).XS s x + 6 = 6
  generalize reSampI I f = J at hI s x
  cases J; dsimp only [pqSampR] at hI; subst hI; rfl

theorem pqECNatReSampG_queryX_bits_le {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSampG w hw f hI Sr capG).queryX g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * capG g + w + 14306 := by
  have hxq := XQ_bits_leG (querySerReSamp Sr f) hw capG g x
  change (nativeQueryCodeG (querySerReSamp Sr f) hw capG).XQ g x + 6 ≤ _
  exact le_trans (Nat.add_le_add_right hxq 6) (by
    dsimp only [ansBridgeReSamp] at hxq ⊢
    omega)

theorem pqECNatReSampG_queryX_slope_le {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSampG w hw f hI Sr capG).queryX g x ≤
      25872 * ((I.dom g).wordEnc w x).length * w + 68 * capG g + w + 3693006 := by
  have hxq := XQ_slope_leG (querySerReSamp Sr f) hw capG g x
  change (nativeQueryCodeG (querySerReSamp Sr f) hw capG).XQ g x + 6 ≤ _
  exact le_trans (Nat.add_le_add_right hxq 6) (by
    dsimp only [reSampI]
    change 25872 * ((I.dom g).wordEnc w x).length * w + 68 * capG g + w + 3693000 + 6 ≤ _
    omega)

theorem pqECNatReSampG_queryX_le {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat)
    (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSampG w hw f hI Sr capG).queryX g x ≤
      25872 * ((I.dom g).wordEnc w x).length * w + 537 * capG g + w + 3693006 :=
  le_trans (pqECNatReSampG_queryX_slope_le w hw f hI Sr capG g x) (by omega)

end PerTagQuerySer

/-! ## 3. Concrete `auSigDdhCapG nIO` on `pqAuthSigAndDdhIface` and closed `RedGenOK1 35` -/

/-- Per-tag answer cap on `pqAuthSigAndDdhIface` for `Auth` `sig` / `gdh`: `8` bits on 1-bit `Bool`
DDH answers (`.inr (.inr ())`), and `4 * nIO` bits on all primitive / signature tags. -/
@[expose] def auSigDdhCapG (nIO : Nat) : pqAuthSigAndDdhIface.Tag → Nat
  | .inr (.inr ()) => 8
  | _ => 4 * nIO

/-- **Extensional identity:** because `(pqAuthSigAndDdhIface.cod (.inr (.inr ()))).denote =
Bool`, every `y : Bool` has `(layEnc sEnc .bool y).length = 1`, which satisfies both `1 ≤ 8` and
`1 ≤ 4 * nIO` whenever `8 ≤ 4 * nIO`. Hence `nativeAnsAG pqAuthSigDdhAnsBridge (auSigDdhCapG nIO)`
equals `pqAuthSigDdhAnsBridge.nativeAnsA (4 * nIO)`. -/
theorem auSigDdh_nativeAnsAG_eq {nIO : Nat} (h8 : 8 ≤ 4 * nIO) :
    nativeAnsAG pqAuthSigDdhAnsBridge (auSigDdhCapG nIO) =
      pqAuthSigDdhAnsBridge.nativeAnsA (4 * nIO) := by
  funext g x y
  rcases g with t | (m | ⟨⟩)
  · rfl
  · rfl
  · apply propext
    let g0 : pqAuthSigAndDdhIface.Tag := .inr (.inr () : SignalPqxdh.Costed.sigAndDdhOracle.Tag)
    have hlen : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g0) y).length = 1 := by
      let b : Bool := y
      have hb : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g0) y).length =
          (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) b).length := rfl
      rw [hb, Native.PqAnsBridge.bool_layEnc]
      cases b <;> rfl
    dsimp only [nativeAnsAG, PqIfaceAnsBridge.nativeAnsA, auSigDdhCapG]
    change (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g0) y).length ≤ 8 ↔
      (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g0) y).length ≤ 4 * nIO
    rw [hlen]
    omega

theorem auSigDdhCapG_le {nIO : Nat} (h8 : 8 ≤ 4 * nIO) (g : pqAuthSigAndDdhIface.Tag) :
    auSigDdhCapG nIO g ≤ 4 * nIO := by
  rcases g with _ | (_ | ⟨⟩) <;> dsimp only [auSigDdhCapG] <;> omega

/-- Native macro-free `ExtCodeC` on `reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)` with per-tag
cap `auSigDdhCapG nIO`. -/
@[expose] def pqECNatAuthSigDdhG (w : Nat) (hw : 0 < w) (nIO : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) (auSigDdhCapG nIO)

/-! ## 4. RES-Compatible Per-Tag `Auth` Answer Caps (`2 ^ 17` / `2 ^ 18` / `8` / `cap`) -/

/-- Per-tag answer-bit cap on `AuthPTag`:
- `8` bits on `Bool`-codomain tags (`.isCanonical`, `.sigVerify`),
- `cap` (`2 ^ 23`) on variable-size SPQR/AEAD tags,
- `2 ^ 18` bits on KEM keygen/encaps tags,
- `2 ^ 17` (`= pqPrimAnsBudget`) on all 11 other fixed-output primitive tags. -/
@[expose] def auPTagCapG (cap : Nat) : AuthPTag → Nat
  | .inl .isCanonical | .inl (.sigVerify _) => 8
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => cap
  | .inl .kemKeyGen | .inl .kemEncaps => 2 ^ 18
  | _ => 2 ^ 17

/-- Per-tag answer-bit cap on `pqAuthPrimIface` (`Auth` `shcr`, `ck`, `cpa`). -/
abbrev auAuthPrimCapG (cap : Nat) : pqAuthPrimIface.Tag → Nat :=
  auPTagCapG cap

/-- Per-tag answer-bit cap on `pqAuthSigAndDdhIface` (`Auth` `sig`, `gdh`):
`auPTagCapG cap` on `.inl t`, `2 ^ 17` on `.inr (.inl _)` (`sig`), and `8` on `.inr (.inr ())` (`ddh`). -/
@[expose] def auAuthSigDdhCapG (cap : Nat) : pqAuthSigAndDdhIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr (.inl _) => 2 ^ 17
  | .inr (.inr ()) => 8

/-- Per-tag answer-bit cap on `pqPrfMkIface` (`Auth` `msgk`): `2 ^ 17` on `.inr _`. -/
@[expose] def auPrfMkCapG (cap : Nat) : pqPrfMkIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr _ => 2 ^ 17

/-- Per-tag answer-bit cap on `pqPrfHmacIface` (`Auth` `int`): `2 ^ 17` on `.inr _`. -/
@[expose] def auPrfHmacCapG (cap : Nat) : pqPrfHmacIface.Tag → Nat
  | .inl t => auPTagCapG cap t
  | .inr _ => 2 ^ 17

theorem auPTagCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (t : AuthPTag) :
    auPTagCapG cap t ≤ cap := by
  rcases t with t | t <;> cases t <;> dsimp only [auPTagCapG] <;> omega

theorem auAuthSigDdhCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqAuthSigAndDdhIface.Tag) :
    auAuthSigDdhCapG cap g ≤ cap := by
  rcases g with t | (_ | ⟨⟩)
  · exact auPTagCapG_le h18 t
  · dsimp only [auAuthSigDdhCapG]; omega
  · dsimp only [auAuthSigDdhCapG]; omega

theorem auPrfMkCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqPrfMkIface.Tag) :
    auPrfMkCapG cap g ≤ cap := by
  rcases g with t | _
  · exact auPTagCapG_le h18 t
  · dsimp only [auPrfMkCapG]; omega

theorem auPrfHmacCapG_le {cap : Nat} (h18 : 2 ^ 18 ≤ cap) (g : pqPrfHmacIface.Tag) :
    auPrfHmacCapG cap g ≤ cap := by
  rcases g with t | _
  · exact auPTagCapG_le h18 t
  · dsimp only [auPrfHmacCapG]; omega

/-- Generic bridge: `ShortAnsAt W ansW (B.toQ g x) (B.ansFwd g x y)` is equivalent to
`(layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x)`. -/
theorem layEnc_le_of_shortAnsAt {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) {ansW : W.Domain → Nat} {g : I.Tag} {x : (I.dom g).denote}
    {y : (I.cod g).denote} (h : ShortAnsAt W ansW (B.toQ g x) (B.ansFwd g x y)) :
    (layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x) := by
  unfold ShortAnsAt at h
  rw [B.pair_encode_split g x y, List.length_append] at h
  omega

/-- Identifies the 4 variable-size SPQR/AEAD `AuthPTag`s (so the remaining 15 fixed-output tags
satisfy `isVarAuthPTag t = false` unconditionally). -/
@[expose] def isVarAuthPTag : AuthPTag → Bool
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => true
  | _ => false

theorem auPTagCapG_of_layEnc_le {cap : Nat} (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hlen : (layEnc sEnc (pqAuthPrimAnsBridge.codLay t) y).length ≤ pqPrimAnsBudget (t.enc x))
    (hVar : isVarAuthPTag t = true → pqPrimAnsBudget (t.enc x) ≤ cap) :
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap) t x y := by
  dsimp only [nativeAnsAG, auAuthPrimCapG]
  rcases t with t0 | t0
  · cases t0 with
    | isCanonical =>
        let b : Bool := y
        have hb : (layEnc sEnc (pqAuthPrimAnsBridge.codLay (.inl .isCanonical)) y).length =
            (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) b).length := rfl
        rw [hb, Native.PqAnsBridge.bool_layEnc]
        dsimp only [auPTagCapG]
        cases b <;> decide
    | sigVerify m =>
        let b : Bool := y
        have hb : (layEnc sEnc (pqAuthPrimAnsBridge.codLay (.inl (.sigVerify m))) y).length =
            (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) b).length := rfl
        rw [hb, Native.PqAnsBridge.bool_layEnc]
        dsimp only [auPTagCapG]
        cases b <;> decide
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ | kemKeyGen | kemEncaps | kemDecaps
    | hkdfDerive96 _ =>
        dsimp only [AuthPTag.enc, PTag.enc, pqPrimAnsBudget, auPTagCapG] at hlen ⊢
        omega
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        dsimp only [AuthPTag.enc, SignalPqxdh.Costed.FirstMsgPTag.enc,
          pqPrimAnsBudget, auPTagCapG] at hlen ⊢
        omega
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        have hv := hVar rfl
        dsimp only [auPTagCapG] at hlen hv ⊢
        omega

/-- **RES-compatibility lemma on `AuthPTag` (Condition `(1)`):**
- On all 15 fixed-output `AuthPTag`s (`isVarAuthPTag t = false`), `ShortAnsAt primSpec pqPrimAnsBudget`
  implies `nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)` **unconditionally** (for every `cap`!).
- On the 4 variable-size SPQR/AEAD tags, it holds whenever `pqPrimAnsBudget (t.enc x) ≤ cap`. -/
theorem auPTagCapG_of_shortAnsAt {cap : Nat} (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote)
    (hShort : ShortAnsAt primSpec pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x)
      (pqAuthPrimAnsBridge.ansFwd t x y))
    (hVar : isVarAuthPTag t = true → pqPrimAnsBudget (t.enc x) ≤ cap) :
    nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap) t x y :=
  auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqAuthPrimAnsBridge hShort) hVar

/-- **Unconditional RES-compatibility lemma on all 15 fixed `AuthPTag`s + all `sig`/`ddh` challenger
tags (`ShortAnsAt pqChalAnsBudget → nativeAnsAG (auAuthSigDdhCapG cap)`).** -/
theorem auAuthSigDdhCapG_of_shortAnsAt {cap : Nat} (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      (pqAuthSigDdhAnsBridge.toQ g x) (pqAuthSigDdhAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap) g x y := by
  rcases g with t | (m | ⟨⟩)
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hShort)
      (fun ht => hVar ht)
  · have hlen := layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hShort
    dsimp only [nativeAnsAG, auAuthSigDdhCapG, pqAuthSigDdhAnsBridge, pqChalAnsBudget] at hlen ⊢
    exact hlen
  · let b : Bool := y
    have hb : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay
          (.inr (.inr () : SignalPqxdh.Costed.sigAndDdhOracle.Tag))) y).length =
        (layEnc sEnc (Native.Layout.Lay.bool (S := pqAtomicSig)) b).length := rfl
    dsimp only [nativeAnsAG, auAuthSigDdhCapG]
    rw [hb, Native.PqAnsBridge.bool_layEnc]
    cases b <;> decide

/-- **RES-compatibility lemma on `pqPrfMkIface` (`ShortAnsAt pqChalAnsBudget → nativeAnsAG`).** -/
theorem auPrfMkCapG_of_shortAnsAt {cap : Nat} (g : pqPrfMkIface.Tag)
    (x : (pqPrfMkIface.dom g).denote) (y : (pqPrfMkIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
      (pqPrfMkAnsBridge.toQ g x) (pqPrfMkAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqPrfMkAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG cap) g x y := by
  rcases g with t | s
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqPrfMkAnsBridge hShort)
      (fun ht => hVar ht)
  · have hlen := layEnc_le_of_shortAnsAt pqPrfMkAnsBridge hShort
    dsimp only [nativeAnsAG, auPrfMkCapG, pqPrfMkAnsBridge, pqChalAnsBudget] at hlen ⊢
    exact hlen

/-- **RES-compatibility lemma on `pqPrfHmacIface` (`ShortAnsAt pqChalAnsBudget → nativeAnsAG`).** -/
theorem auPrfHmacCapG_of_shortAnsAt {cap : Nat} (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (y : (pqPrfHmacIface.cod g).denote)
    (hShort : ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
      (pqPrfHmacAnsBridge.toQ g x) (pqPrfHmacAnsBridge.ansFwd g x y))
    (hVar : (match g with | .inl t => isVarAuthPTag t | .inr _ => false) = true →
      pqChalAnsBudget (pqPrfHmacAnsBridge.toQ g x) ≤ cap) :
    nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG cap) g x y := by
  rcases g with t | m
  · exact auPTagCapG_of_layEnc_le t x y (layEnc_le_of_shortAnsAt pqPrfHmacAnsBridge hShort)
      (fun ht => hVar ht)
  · have hlen := layEnc_le_of_shortAnsAt pqPrfHmacAnsBridge hShort
    dsimp only [nativeAnsAG, auPrfHmacCapG, pqPrfHmacAnsBridge, pqChalAnsBudget] at hlen ⊢
    exact hlen

/-- Concrete native macro-free `ExtCodeC` bundles with RES-compatible per-tag `Auth` caps. -/
@[expose] def pqECNatAuthPrimG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) (auAuthPrimCapG cap)

@[expose] def pqECNatAuthSigDdhCapG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) (auAuthSigDdhCapG cap)

@[expose] def pqECNatPrfMkG (w : Nat) (hw6 : 6 ≤ w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) :=
  pqECNatReSampG w (by omega) (pqBaseSampFn w (by omega)) rfl (pqPrfMkQuerySer hw6)
    (auPrfMkCapG cap)

@[expose] def pqECNatPrfHmacG (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqPrfHmacQuerySer hw) (auPrfHmacCapG cap)

/-- **Exact `.pow8` `queryX` bound on `pqECNatAuthPrimG` (`≤ 49 * |encode| + 8,927,398`, hence
`≤ 8,950,000` whenever `x.length ≤ 32`, `> 40×` slack per call — Condition `(2)`!).** -/
theorem pqECNatAuthPrimG_pow8_queryX_le {w cap : Nat} (hw : 0 < w) (hw192 : w ≤ 192)
    (x : Bytes) (hx : x.length ≤ 32) :
    (pqECNatAuthPrimG w hw cap).queryX (.inl .pow8) x ≤ 8950000 := by
  have hq := pqECNatReSampG_queryX_bits_le w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw)
    (auAuthPrimCapG cap) (.inl .pow8) x
  have hcap : auAuthPrimCapG cap (.inl .pow8) = 2 ^ 17 := rfl
  have henc : (BitCodec.encode (PrimQuery.pow8 x)).length ≤ 10 + (9 * x.length + 1) := by
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode x).length ≤ _
    rw [List.length_append, Native.PqLay.bytes_encode_length]
    have h3 : (BitCodec.encode (3 : Nat)).length ≤ 10 :=
      Native.PqQuerySer.ptagIdx_encode_len_le .pow8
    omega
  dsimp only [pqECNatAuthPrimG]
  refine le_trans hq ?_
  dsimp only [pqAuthPrimAnsBridge, AuthPTag.enc, PTag.enc]
  rw [hcap]
  omega

theorem pqECNatAuthSigDdhCapG_pow8_queryX_le {w cap : Nat} (hw : 0 < w) (hw192 : w ≤ 192)
    (x : Bytes) (hx : x.length ≤ 32) :
    (pqECNatAuthSigDdhCapG w hw cap).queryX (.inl (.inl .pow8)) x ≤ 8950000 := by
  have hq := pqECNatReSampG_queryX_bits_le w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw)
    (auAuthSigDdhCapG cap) (.inl (.inl .pow8)) x
  have hcap : auAuthSigDdhCapG cap (.inl (.inl .pow8)) = 2 ^ 17 := rfl
  have henc : (BitCodec.encode (Sum.inl (PrimQuery.pow8 x) :
        (primSpec + sigAndDdhSpec).Domain)).length ≤ 1 + (10 + (9 * x.length + 1)) := by
    change (false :: (BitCodec.encode (3 : Nat) ++ BitCodec.encode x)).length ≤ _
    rw [List.length_cons, List.length_append, Native.PqLay.bytes_encode_length]
    have h3 : (BitCodec.encode (3 : Nat)).length ≤ 10 :=
      Native.PqQuerySer.ptagIdx_encode_len_le .pow8
    omega
  dsimp only [pqECNatAuthSigDdhCapG]
  refine le_trans hq ?_
  dsimp only [pqAuthSigDdhAnsBridge, Native.PqAnsBridge.pqAuthSigDdhToQ, AuthPTag.enc, PTag.enc]
  rw [hcap]
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
