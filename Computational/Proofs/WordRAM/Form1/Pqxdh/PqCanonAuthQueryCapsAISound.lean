/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Query/Answer Bounds, Canonical `reSamp` Transfer, & Generic 1/2-Stage Engines (`PqCanonAuthQueryCapsAISound`)

Untrusted proof helper module (`std3` axioms only) extracted from `PqCanonAuthQueryCaps`.
Proves `ptagArgChk_sound`, `ptagOutLev_sound`, `sigDdhOutLev_sound`, `authQSh_sound`,
`canonPrimReSamp_transfer`, `canonSigDdhReSamp_transfer`, and generic `ImplAnsOK` engines
`oneStage_sigDdh_implAnsOK_cap` and `twoStage_prim_implAnsOK_cap`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec ShortAnsAt instBitCodecList natToBits)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open _root_.ReductionDsl (AtomicSort Comp CostedReduction Env Expr Iface Mid Ops Sig
  TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PrimQuery Setup authSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQenc msgKeysT
  pqAuthPrimIface pqAuthSigAndDdhIface preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2 wireRun1
  wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl
  wireRunFuel_inr_succ wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc layEncList tagPay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagAnsFwd authPTagLay
  fmTagLay fmTagLay_layEnc_primAnswer pbLay_layEnc pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2 canonAuthSigDdhC
  canonAuthSigDdhQuery canonAuthSigDdhR mapQueryComp tightWidths widenPBE widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auAuthSigDdhCapG_of_shortAnsAt auPTagCapG_of_shortAnsAt isVarAuthPTag layEnc_le_of_shortAnsAt
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (compQFit_mapQueryComp_in
  pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (GsuppLeaf gsupp_mapQueryComp_subset_in)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK canonAuthPTagQuery_gsupp
  canonAuthPTagQuery_gsupp_prim gsupp_canonPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff gsupp_reSampC_eq)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (AuPrimShortY
  AuPrimVarBudLe AuSigDdhShortY AuSigVarBudLe ImplAnsOK PrimMid2 auPrimRestrictImpl
  auPrimRestrictImpl_shortY auSigDdhRestrictImpl auSigDdhRestrictImpl_shortY authMinAnsCap
  encode_bytes_length implAnsOK_of_shortQ reSampAns support_simulateQ_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs (BLen BaseValLev EnvLev
  EnvLevShp TyLev ValLev authQSh baseLevConst blen_eval_normL blen_eval_of_leB bundleSh compPostOK
  compPostOK_sound envLev1 envLev2 envLev3 hdrSh preKeyMsgSh ptagArgChk ptagOutLev sigDdhArgChk
  sigDdhOutLev stInv tyLevConst tyLevLeB tyLevNormL valLev_normL valLev_of_leB valLev_weaken_Li)

private theorem encode_bv8_length (b : BitVec 8) : (BitCodec.encode b).length = 8 := by
  change (List.ofFn fun (i : Fin 8) => b.getLsbD i.val).length = 8
  exact List.length_ofFn

private theorem encode_bv8_list_length (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  change (instBitCodecList.encodeList bs).length = 9 * bs.length + 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [instBitCodecList.encodeList, List.length_cons, List.length_append,
        encode_bv8_length, ih]
      omega

mutual
private theorem valLev_const_of_layEnc_le {L M L1 L2 L3 L4 B C : ℕ} (hBC : B / 9 ≤ C) :
    ∀ {u : Ty pqAtomicSig} (ly : Lay u) (y : u.denote),
      (layEnc sEnc ly y).length ≤ B →
      ValLev L M L1 L2 L3 L4 u (tyLevConst (.const C) u) y
  | _, .unit, _, _ | _, .bool, _, _ => trivial
  | _, .base (AtomicSort.pbytes w) _, bs, hlen => by
      simp only [layEnc] at hlen
      change (BitCodec.encode (bs : Bytes)).length ≤ B at hlen
      rw [encode_bytes_length] at hlen
      dsimp only [ValLev, BaseValLev, tyLevConst, baseLevConst, BLen.const, BLen.eval]
      omega
  | _, .base (AtomicSort.bytes w) _, bs, hlen => by
      simp only [layEnc] at hlen
      change (BitCodec.encode (bs : List (BitVec 8))).length ≤ B at hlen
      rw [encode_bv8_list_length] at hlen
      dsimp only [ValLev, BaseValLev, tyLevConst, baseLevConst, BLen.const, BLen.eval]
      omega
  | _, .base AtomicSort.pu32 _, _, _ | _, .base AtomicSort.u8 _, _, _
  | _, .base AtomicSort.u32 _, _, _ | _, .base AtomicSort.u64 _, _, _
  | _, .base AtomicSort.bv128 _, _, _ | _, .base AtomicSort.bv256 _, _, _
  | _, .base AtomicSort.bv512 _, _, _ | _, .base (AtomicSort.fin _) _, _, _
  | _, .base AtomicSort.pk _, _, _ | _, .base AtomicSort.idKey _, _, _
  | _, .base AtomicSort.plain _, _, _ | _, .base AtomicSort.pt _, _, _
  | _, .base AtomicSort.ghostSt _, _, _ | _, .base AtomicSort.binSt _, _, _ => trivial
  | _, .nat, _, _ | _, .natFix _, _, _ => trivial
  | _, .opt _, none, _ => trivial
  | _, .opt ly, some a, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact valLev_const_of_layEnc_le hBC ly a (by omega)
  | _, .prod ly1 ly2, p, hlen => by
      simp only [layEnc, List.length_append] at hlen
      exact ⟨valLev_const_of_layEnc_le hBC ly1 p.1 (by omega),
        valLev_const_of_layEnc_le hBC ly2 p.2 (by omega)⟩
  | _, .sum ly1 _, .inl a, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact valLev_const_of_layEnc_le hBC ly1 a (by omega)
  | _, .sum _ ly2, .inr b, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact valLev_const_of_layEnc_le hBC ly2 b (by omega)
  | _, .list ly, xs, hlen => by
      simp only [layEnc] at hlen
      induction xs with
      | nil => intro a ha; cases ha
      | cons x xs ih =>
          simp only [layEncList, List.length_cons, List.length_append] at hlen
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact valLev_const_of_layEnc_le hBC ly a (by omega)
          · exact ih (by omega) a ha'
  | _, .tag tl, v, hlen => by
      simp only [layEnc, List.length_append] at hlen
      exact valLev_const_of_tagPay_le hBC tl v (by omega)

private theorem valLev_const_of_tagPay_le {L M L1 L2 L3 L4 B C : ℕ} (hBC : B / 9 ≤ C) :
    ∀ {u : Ty pqAtomicSig} (tl : TagLay u) (y : u.denote),
      (tagPay sEnc tl y).length ≤ B →
      ValLev L M L1 L2 L3 L4 u (tyLevConst (.const C) u) y
  | _, .one ly, v, hlen => by
      simp only [tagPay] at hlen; exact valLev_const_of_layEnc_le hBC ly v hlen
  | _, .cons ly _, .inl a, hlen => by
      simp only [tagPay] at hlen; exact valLev_const_of_layEnc_le hBC ly a hlen
  | _, .cons _ tl, .inr b, hlen => by
      simp only [tagPay] at hlen; exact valLev_const_of_tagPay_le hBC tl b hlen
end

theorem primQuery_spqrSend_enc_len (k r : Bytes) (hk : k.length ≤ 14600)
    (hr : r.length ≤ 14600) :
    (BitCodec.encode (PrimQuery.spqrInitSend k r)).length ≤ 262812 := by
  have h14 : (BitCodec.encode (14 : Nat)).length = 10 := by simp [BitCodec.encode, natToBits]
  change (BitCodec.encode (14 : Nat) ++ BitCodec.encode k ++ BitCodec.encode r).length ≤ 262812
  rw [List.length_append, List.length_append, h14, encode_bytes_length, encode_bytes_length]
  omega

theorem primQuery_spqrRecv_enc_len {L : ℕ} (k m : Bytes) (hk : k.length ≤ 14600)
    (hm : m.length ≤ L) :
    (BitCodec.encode (PrimQuery.spqrInitRecv k m)).length ≤ 131412 + 9 * L := by
  have h15 : (BitCodec.encode (15 : Nat)).length = 10 := by simp [BitCodec.encode, natToBits]
  change (BitCodec.encode (15 : Nat) ++ BitCodec.encode k ++ BitCodec.encode m).length ≤
    131412 + 9 * L
  rw [List.length_append, List.length_append, h15, encode_bytes_length, encode_bytes_length]
  omega

private theorem aead_enc_len_aux {L : ℕ} (tag : ℕ) (htag : (BitCodec.encode tag).length = 12)
    (mk : msgKeysT.denote) (ad msg : Bytes)
    (hmk : mk.1.length + (mk.2.1.length + mk.2.2.length) ≤ 45000)
    (had : ad.length + msg.length ≤ 160000 + 2 * L) :
    (BitCodec.encode tag ++
      (BitCodec.encode mk.1 ++ BitCodec.encode mk.2.1 ++ BitCodec.encode mk.2.2) ++
      BitCodec.encode ad ++ BitCodec.encode msg).length ≤ 1845017 + 18 * L := by
  have hm1 := encode_bytes_length mk.1; have hm2 := encode_bytes_length mk.2.1
  have hm3 := encode_bytes_length mk.2.2
  simp only [List.length_append, htag, hm1, hm2, hm3, encode_bytes_length]; omega

theorem primQuery_aeadEnc_enc_len {L : ℕ} (mk : msgKeysT.denote) (ad pt : Bytes)
    (hmk : mk.1.length + (mk.2.1.length + mk.2.2.length) ≤ 45000)
    (hadpt : ad.length + pt.length ≤ 160000 + 2 * L) :
    (BitCodec.encode (PrimQuery.aeadEnc (SignalPqxdh.Costed.msgKeysOfV mk) ad pt)).length ≤
      1845017 + 18 * L :=
  aead_enc_len_aux 17 (by simp [BitCodec.encode, natToBits]) mk ad pt hmk hadpt

theorem primQuery_aeadDec_enc_len {L : ℕ} (mk : msgKeysT.denote) (ad ct : Bytes)
    (hmk : mk.1.length + (mk.2.1.length + mk.2.2.length) ≤ 45000)
    (hadct : ad.length + ct.length ≤ 160000 + 2 * L) :
    (BitCodec.encode (PrimQuery.aeadDec (SignalPqxdh.Costed.msgKeysOfV mk) ad ct)).length ≤
      1845017 + 18 * L :=
  aead_enc_len_aux 18 (by simp [BitCodec.encode, natToBits]) mk ad ct hmk hadct

private theorem spqrSend_chk_bounds {L M L1 L2 L3 L4 : ℕ} {bk br : BLen} {k r : Bytes}
    (hchk : (bk.leB (.const 14600) && br.leB (.const 14600)) = true)
    (hk0 : k.length ≤ bk.eval L M L1 L2 L3 L4) (hr0 : r.length ≤ br.eval L M L1 L2 L3 L4) :
    k.length ≤ 14600 ∧ r.length ≤ 14600 := by
  simp only [Bool.and_eq_true] at hchk
  exact ⟨by simpa [BLen.const, BLen.eval] using le_trans hk0 (blen_eval_of_leB hchk.1),
         by simpa [BLen.const, BLen.eval] using le_trans hr0 (blen_eval_of_leB hchk.2)⟩

private theorem spqrRecv_chk_bounds {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    {bk bm : BLen} {k m : Bytes}
    (hchk : (bk.leB (.const 14600) && bm.normL.leB ⟨0, 1, 0, 0, 0, 0, 0⟩) = true)
    (hk0 : k.length ≤ bk.eval L M L1 L2 L3 L4) (hm0 : m.length ≤ bm.eval L M L1 L2 L3 L4) :
    k.length ≤ 14600 ∧ m.length ≤ L := by
  simp only [Bool.and_eq_true] at hchk
  refine ⟨by simpa [BLen.const, BLen.eval] using le_trans hk0 (blen_eval_of_leB hchk.1), ?_⟩
  have h1 := le_trans hm0 (blen_eval_normL hL bm)
  have h2 := blen_eval_of_leB (L := L) (M := M) (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) hchk.2
  dsimp only [BLen.eval] at h1 h2; omega

private theorem aead_chk_bounds {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    {bm1 bm2 bm3 bad bmsg : BLen} {mk : msgKeysT.denote} {ad msg : Bytes}
    (hchk : ((bm1.add (bm2.add bm3)).normL.leB (.const 45000) &&
             (bad.add bmsg).normL.leB ⟨160000, 2, 0, 0, 0, 0, 0⟩) = true)
    (h1 : mk.1.length ≤ bm1.eval L M L1 L2 L3 L4)
    (h2 : mk.2.1.length ≤ bm2.eval L M L1 L2 L3 L4)
    (h3 : mk.2.2.length ≤ bm3.eval L M L1 L2 L3 L4)
    (ha : ad.length ≤ bad.eval L M L1 L2 L3 L4)
    (hm : msg.length ≤ bmsg.eval L M L1 L2 L3 L4) :
    mk.1.length + (mk.2.1.length + mk.2.2.length) ≤ 45000 ∧ ad.length + msg.length ≤ 160000 + 2 * L := by
  simp only [Bool.and_eq_true] at hchk
  have hmk0 : mk.1.length + (mk.2.1.length + mk.2.2.length) ≤ (bm1.add (bm2.add bm3)).eval L M L1 L2 L3 L4 := by
    dsimp only [BLen.add, BLen.eval] at h1 h2 h3 ⊢; simp only [Nat.add_mul]; omega
  have had0 : ad.length + msg.length ≤ (bad.add bmsg).eval L M L1 L2 L3 L4 := by
    dsimp only [BLen.add, BLen.eval] at ha hm ⊢; simp only [Nat.add_mul]; omega
  have hm1 := le_trans hmk0 (blen_eval_normL hL _)
  have hm2 := blen_eval_of_leB (L := L) (M := M) (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) hchk.1
  have ha1 := le_trans had0 (blen_eval_normL hL _)
  have ha2 := blen_eval_of_leB (L := L) (M := M) (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) hchk.2
  dsimp only [BLen.const, BLen.eval] at hm1 hm2 ha1 ha2; exact ⟨by omega, by omega⟩

theorem ptagArgChk_sound {n cap L M L1 L2 L3 L4 : ℕ}
    (hLn : L ≤ n / 9) (hL : L1 + L2 + L3 + L4 ≤ L) (hcap : authMinAnsCap n ≤ cap)
    (t : AuthPTag) (se : TyLev t.dom) (x : t.dom.denote)
    (hchk : ptagArgChk t se = true)
    (hx : ValLev L M L1 L2 L3 L4 t.dom se x) :
    AuPrimVarBudLe cap t x := by
  have h9L : 9 * L ≤ n := by have := Nat.mul_div_le n 9; omega
  have h218 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  rcases t with t0 | t0
  · intro hv; cases t0 <;> simp [isVarAuthPTag] at hv
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        intro hv; simp [isVarAuthPTag] at hv
    | spqrInitSend p c =>
        intro _; obtain ⟨hk, hr⟩ := spqrSend_chk_bounds hchk hx.1 hx.2
        have henc := primQuery_spqrSend_enc_len x.1 x.2 hk hr
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget]; unfold authMinAnsCap at hcap; omega
    | spqrInitRecv p c =>
        intro _; obtain ⟨hk, hm⟩ := spqrRecv_chk_bounds hL hchk hx.1 hx.2
        have henc := primQuery_spqrRecv_enc_len x.1 x.2 hk hm
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget]; unfold authMinAnsCap at hcap; omega
    | aeadEnc a m c =>
        rcases x with ⟨mk, ad, pt⟩
        intro _; obtain ⟨hmk, hadpt⟩ := aead_chk_bounds hL hchk hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
        have henc := primQuery_aeadEnc_enc_len mk ad pt hmk hadpt
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget]
        unfold authMinAnsCap at hcap; omega
    | aeadDec a c m =>
        rcases x with ⟨mk, ad, ct⟩
        intro _; obtain ⟨hmk, hadct⟩ := aead_chk_bounds hL hchk hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
        have henc := primQuery_aeadDec_enc_len mk ad ct hmk hadct
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget]
        unfold authMinAnsCap at hcap; omega

private theorem sigDdhArgChk_sound {n cap L M L1 L2 L3 L4 : ℕ}
    (hLn : L ≤ n / 9) (hL : L1 + L2 + L3 + L4 ≤ L) (hcap : authMinAnsCap n ≤ cap)
    (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hchk : sigDdhArgChk g se = true)
    (hx : ValLev L M L1 L2 L3 L4 (pqAuthSigAndDdhIface.dom g) se x) :
    AuSigVarBudLe cap g x := by
  rcases g with t | _
  · exact ptagArgChk_sound hLn hL hcap t se x hchk hx
  · intro hv; simp at hv

theorem ptagOutLev_sound {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (t : AuthPTag) (se : TyLev t.dom) (x : t.dom.denote) (y : t.cod.denote)
    (hchk : ptagArgChk t se = true)
    (hx : ValLev L M L1 L2 L3 L4 t.dom se x)
    (hy : AuPrimShortY t x y) :
    ValLev L M L1 L2 L3 L4 t.cod (ptagOutLev t) y := by
  have h218 : (2 : ℕ) ^ 18 = 262144 := by norm_num
  unfold AuPrimShortY ShortAnsAt at hy
  rw [pqAuthPrimAnsBridge.pair_encode_split t x y, List.length_append] at hy
  change (BitCodec.encode (AuthPTag.enc t x)).length + (layEnc sEnc (authPTagLay t) y).length ≤
    (BitCodec.encode (AuthPTag.enc t x)).length + pqPrimAnsBudget (AuthPTag.enc t x) at hy
  have hy : (layEnc sEnc (authPTagLay t) y).length ≤ pqPrimAnsBudget (AuthPTag.enc t x) := by omega
  rcases t with t0 | t0
  · have hb : pqPrimAnsBudget (AuthPTag.enc (.inl t0) x) = 2 ^ 17 := by cases t0 <;> rfl
    rw [hb] at hy
    cases t0 <;> exact valLev_const_of_layEnc_le (B := 2 ^ 17) (C := 14564) (by decide)
      (authPTagLay _) y (by omega)
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget] at hy
        exact valLev_const_of_layEnc_le (B := 2 ^ 17) (C := 14564) (by decide)
          (authPTagLay _) y (by omega)
    | spqrInitSend p c =>
        obtain ⟨hk, hr⟩ := spqrSend_chk_bounds hchk hx.1 hx.2
        have henc := primQuery_spqrSend_enc_len x.1 x.2 hk hr
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget] at hy
        exact valLev_const_of_layEnc_le (B := 787768) (C := 87530) (by decide)
          (authPTagLay (.inr (.spqrInitSend p c))) y (by omega)
    | spqrInitRecv p c =>
        rcases x with ⟨k, m⟩
        obtain ⟨hk, hm⟩ := spqrRecv_chk_bounds hL hchk hx.1 hx.2
        have henc := primQuery_spqrRecv_enc_len k m hk hm
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget] at hy
        have hl : (layEnc sEnc (authPTagLay (.inr (.spqrInitRecv p c))) y).length ≤ 524968 + 18 * L := by omega
        have heq : layEnc sEnc (authPTagLay (.inr (.spqrInitRecv p c))) y =
            BitCodec.encode (y : Option (Bytes × Option Bytes)) := fmTagLay_layEnc_primAnswer (.spqrInitRecv p c) (k, m) y
        rw [heq] at hl
        rcases y with _ | ⟨stB, salt?⟩; · trivial
        change (true :: BitCodec.encode ((stB : Bytes), (salt? : Option Bytes))).length ≤ _ at hl
        rw [List.length_cons, encode_prod_length, encode_bytes_length] at hl; dsimp only at hl
        refine ⟨by dsimp only [ValLev, BaseValLev, ptagOutLev, BLen.eval]; omega, ?_⟩
        rcases salt? with _ | s; · trivial
        change 9 * (stB : Bytes).length + 1 + (true :: BitCodec.encode (s : Bytes)).length + 1 ≤ _ at hl
        rw [List.length_cons, encode_bytes_length] at hl
        dsimp only [ValLev, BaseValLev, ptagOutLev, BLen.eval]; omega
    | aeadEnc a m c =>
        rcases x with ⟨mk, ad, pt⟩
        obtain ⟨hmk, hadpt⟩ := aead_chk_bounds hL hchk hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
        have henc := primQuery_aeadEnc_enc_len mk ad pt hmk hadpt
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget] at hy
        have hl : (layEnc sEnc (authPTagLay (.inr (.aeadEnc a m c))) y).length ≤ 3952178 + 36 * L := by omega
        simp only [authPTagLay, fmTagLay, sEnc_eq_aEnc, pbLay_layEnc] at hl
        have hct : ((inferInstance : BitCodec Bytes).encode y).length = 9 * (y : Bytes).length + 1 :=
          encode_bytes_length y
        rw [hct] at hl; dsimp only [ValLev, BaseValLev, ptagOutLev, BLen.eval]; omega
    | aeadDec a c m =>
        rcases x with ⟨mk, ad, ct⟩
        obtain ⟨hmk, hadct⟩ := aead_chk_bounds hL hchk hx.1.1 hx.1.2.1 hx.1.2.2 hx.2.1 hx.2.2
        have henc := primQuery_aeadDec_enc_len mk ad ct hmk hadct
        dsimp only [AuthPTag.enc, FirstMsgPTag.enc, pqPrimAnsBudget] at hy
        have hl : (layEnc sEnc (authPTagLay (.inr (.aeadDec a c m))) y).length ≤ 3952178 + 36 * L := by omega
        have heq : layEnc sEnc (authPTagLay (.inr (.aeadDec a c m))) y = BitCodec.encode (y : Option Bytes) :=
          fmTagLay_layEnc_primAnswer (.aeadDec a c m) (mk, ad, ct) y
        rw [heq] at hl
        rcases y with _ | pt; · trivial
        change (true :: BitCodec.encode (pt : Bytes)).length ≤ _ at hl
        rw [List.length_cons, encode_bytes_length] at hl
        dsimp only [ValLev, BaseValLev, ptagOutLev, BLen.eval]; omega

private theorem sigDdhOutLev_sound {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hchk : sigDdhArgChk g se = true)
    (hx : ValLev L M L1 L2 L3 L4 (pqAuthSigAndDdhIface.dom g) se x)
    (hy : AuSigDdhShortY g x y) :
    ValLev L M L1 L2 L3 L4 (pqAuthSigAndDdhIface.cod g) (sigDdhOutLev g) y := by
  rcases g with t | (m | ⟨⟩)
  · have hyP : AuPrimShortY t x y := by
      unfold AuSigDdhShortY ShortAnsAt at hy
      unfold AuPrimShortY ShortAnsAt
      rw [pqAuthSigDdhAnsBridge.pair_encode_split (.inl t) x y, List.length_append] at hy
      rw [pqAuthPrimAnsBridge.pair_encode_split t x y, List.length_append]
      have h1 : (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ (.inl t) x)).length =
          1 + (BitCodec.encode (pqAuthPrimAnsBridge.toQ t x)).length := by
        change (false :: BitCodec.encode (AuthPTag.enc t x)).length =
          1 + (BitCodec.encode (AuthPTag.enc t x)).length
        simp [Nat.add_comm]
      have h2 : pqAuthSigDdhAnsBridge.codLay (.inl t) = pqAuthPrimAnsBridge.codLay t := rfl
      have h3 : pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ (.inl t) x) =
          pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ t x) := rfl
      rw [h1, h2, h3] at hy
      omega
    exact ptagOutLev_sound hL t se x y hchk hx hyP
  · have hlen := layEnc_le_of_shortAnsAt pqAuthSigDdhAnsBridge hy
    have hb : pqChalAnsBudget (pqAuthSigDdhAnsBridge.toQ (.inr (.inl m)) x) = 2 ^ 17 := rfl
    rw [hb] at hlen
    exact valLev_const_of_layEnc_le (B := 2 ^ 17) (C := 14564) (by decide)
      (pqAuthSigDdhAnsBridge.codLay (.inr (.inl m))) y hlen
  · trivial

private theorem opt_u32_bytes_enc_ge (o : Option (UInt32 × Bytes)) :
    9 * (match o with | none => 0 | some p => p.2.length) ≤ (BitCodec.encode o).length := by
  rcases o with _ | ⟨id0, bs⟩
  · simp [BitCodec.encode]
  · change 9 * bs.length ≤
      (true :: (BitCodec.encode id0 ++ BitCodec.encode bs)).length
    simp only [List.length_cons, List.length_append, encode_bytes_length]; omega

private theorem authQSh_send {n M : ℕ} (u i : ℕ) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (m0 m1 : Bytes)
    (henc : (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig ++ BitCodec.encode m0 ++
      BitCodec.encode m1).length ≤ n) :
    ∃ L1 L2 L4 : ℕ, L1 + L2 + 0 + L4 ≤ n / 9 ∧
      ValLev (n / 9) M L1 L2 0 L4
        (.prod .nat (.prod .nat (.prod ReductionDsl.bundleT
          (.prod (ReductionDsl.PB SignalPqxdh.authMaxMsgLen) (ReductionDsl.PB SignalPqxdh.authMaxMsgLen)))))
        (none, (none, (bundleSh, (⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩))))
        (u, (i, (ReductionDsl.bundleV bu, (m0, m1)))) := by
  let opkL := match bu.opkB? with | none => 0 | some p => p.2.length
  let L1 := bu.ikB.length
  let L2 := max m0.length m1.length
  let L4 := max (max bu.spkB.length bu.spkSig.length) (max opkL (max bu.pqspkB.length bu.pqspkSig.length))
  refine ⟨L1, L2, L4, ?_, ?_⟩
  · simp only [List.length_append, encode_bytes_length] at henc
    have hopk := opt_u32_bytes_enc_ge bu.opkB?
    dsimp only [L1, L2, L4, opkL] at hopk ⊢; omega
  · dsimp only [bundleSh, ReductionDsl.bundleV, ValLev, BaseValLev, BLen.eval]
    refine ⟨trivial, trivial, ⟨by dsimp [L1]; omega, trivial, by dsimp [L4]; omega,
      by dsimp [L4]; omega, ?_, trivial, by dsimp [L4]; omega, by dsimp [L4]; omega⟩,
      by dsimp [L2]; omega, by dsimp [L2]; omega⟩
    rcases h : bu.opkB? with _ | ⟨_, opk⟩
    · trivial
    · refine ⟨trivial, ?_⟩
      dsimp only [ValLev, BaseValLev, BLen.eval]
      have : opk.length ≤ L4 := by dsimp [L4, opkL]; rw [h]; dsimp only; omega
      omega

private theorem authQSh_recv {n M : ℕ} (k j o : ℕ) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (henc : ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
      BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
      BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
      BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
      BitCodec.encode msg.aeadCt).length ≤ n) :
    ∃ L1 L2 L3 L4 : ℕ, L1 + L2 + L3 + L4 ≤ n / 9 ∧
      ValLev (n / 9) M L1 L2 L3 L4
        (.prod .nat (.prod .nat (.prod .nat SignalPqxdh.Costed.preKeyMsgT)))
        (none, (none, (none, preKeyMsgSh)))
        (k, (j, (o, preKeyMsgV msg))) := by
  let L1 := msg.hdr.ikAPk.length; let L2 := msg.ephAPk.length; let L3 := msg.pqRatchetMsg.length
  let L4 := max (max msg.hdr.ekAPk.length msg.hdr.kemCt.length) msg.aeadCt.length
  refine ⟨L1, L2, L3, L4, ?_, ?_⟩
  · simp only [List.length_append, encode_bytes_length] at henc; dsimp only [L1, L2, L3, L4]; omega
  · dsimp only [preKeyMsgSh, hdrSh, preKeyMsgV, ReductionDsl.hdrV, ValLev, BaseValLev, BLen.eval]
    refine ⟨trivial, trivial, trivial, ⟨by dsimp [L1]; omega, by dsimp [L4]; omega, trivial,
      (by cases msg.hdr.opkId? <;> trivial), trivial, by dsimp [L4]; omega⟩,
      by dsimp [L2]; omega, by dsimp [L3]; omega, by dsimp [L4]; omega⟩

theorem authQSh_sound {S : Setup} {n M : ℕ} (q : AuthQuery S)
    (hn : ((authGame S).encQ q).length ≤ n) :
    ∃ L1 L2 L3 L4 : ℕ, L1 + L2 + L3 + L4 ≤ n / 9 ∧
      ValLev (n / 9) M L1 L2 L3 L4 (authCodec S).Q (authQSh S) ((authCodec S).qenc q) := by
  have henc : (BitCodec.encode q).length ≤ n := hn
  cases q with
  | initPrin _ | corruptIK _ | revealDhSecrets => exact ⟨0, 0, 0, 0, Nat.zero_le _, trivial⟩
  | genSPK _ _ => exact ⟨0, 0, 0, 0, Nat.zero_le _, trivial, trivial⟩
  | genOPK _ _ _ => exact ⟨0, 0, 0, 0, Nat.zero_le _, trivial, trivial, trivial⟩
  | sendOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendOPK u i bu m0 m1) =
          BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
              BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
              BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig) ++
            BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      obtain ⟨L1, L2, L4, hL, hv⟩ := authQSh_send (n := n) (M := M) u.val i.val bu m0 m1 (by simp only [List.length_append]; omega)
      exact ⟨L1, L2, 0, L4, hL, hv⟩
  | sendNoOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendNoOPK u i bu m0 m1) =
          BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
              BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
              BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig) ++
            BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      obtain ⟨L1, L2, L4, hL, hv⟩ := authQSh_send (n := n) (M := M) u.val i.val bu m0 m1 (by simp only [List.length_append]; omega)
      exact ⟨L1, L2, 0, L4, hL, hv⟩
  | recvOPK k j o msg =>
      have hq : BitCodec.encode (AuthQuery.recvOPK k j o msg) =
          BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++
            ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      exact authQSh_recv (n := n) (M := M) k.val j.val o.val msg (by simp only [List.length_append]; omega)
  | recvNoOPK k j o msg =>
      have hq : BitCodec.encode (AuthQuery.recvNoOPK k j o msg) =
          BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++
            ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      exact authQSh_recv (n := n) (M := M) k.val j.val o.val msg (by simp only [List.length_append]; omega)
  | roQuery sec =>
      refine ⟨0, 0, 0, sec.length, ?_, by dsimp only [authCodec, authQenc, authQSh, ValLev, BaseValLev, BLen.eval]; omega⟩
      have hq : BitCodec.encode (AuthQuery.roQuery sec : AuthQuery S) = BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
      rw [hq, List.length_append, encode_bytes_length] at henc; omega
  | registerKey sec =>
      refine ⟨0, 0, 0, sec.length, ?_, by dsimp only [authCodec, authQenc, authQSh, ValLev, BaseValLev, BLen.eval]; omega⟩
      have hq : BitCodec.encode (AuthQuery.registerKey sec : AuthQuery S) = BitCodec.encode (11 : ℕ) ++ BitCodec.encode sec := rfl
      rw [hq, List.length_append, encode_bytes_length] at henc; omega
  | roRootQuery rk dh =>
      refine ⟨0, 0, 0, max rk.length dh.length, ?_, ?_⟩
      · change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ n at henc
        simp only [List.length_append, encode_bytes_length] at henc; omega
      · dsimp only [authCodec, authQenc, authQSh, ValLev, BaseValLev, BLen.eval]
        exact ⟨by have := le_max_left rk.length dh.length; omega, by have := le_max_right rk.length dh.length; omega⟩

/-! ### Canonical `compQFit` + `gsupp` Transfer Across `canonAuthPrimC` / `canonAuthSigDdhC` + `reSampC` -/

private def AuPrimShortPTag (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote) : Prop :=
  ShortAnsAt primSpec pqPrimAnsBudget (AuthPTag.enc t x) (authPTagAnsFwd t x y)

private theorem auPrimShortY_fun_eq : AuPrimShortY = AuPrimShortPTag := rfl

private theorem canonGuardOK_auPrimShortPTag (W : CanonWidths) (t : AuthPTag) :
    CanonGuardOK W AuPrimShortPTag AuPrimShortPTag t := by
  rcases t with t0 | t0 <;> cases t0 <;> intro x y h <;> exact h

private theorem canonGuardOK_auPrimShortY (W : CanonWidths) (t : AuthPTag) :
    CanonGuardOK W AuPrimShortY AuPrimShortY t := by
  rw [auPrimShortY_fun_eq]
  exact canonGuardOK_auPrimShortPTag W t

private theorem widenSpqrRecvDom_eval {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.base (.pbytes 32)) (.base (.pbytes c)))) (ρ : Env Γ) :
    (CanonComp.widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold CanonComp.widenSpqrRecvDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenAeadDom_eval {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (.base (.pbytes a)) (.base (.pbytes b)))))
    (ρ : Env Γ) :
    (CanonComp.widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold CanonComp.widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

private theorem compQFit_canonAuthPTagQuery_varBudLe_gen {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (cap : ℕ)
    (mkQ : ∀ {Δ : List (Ty pqAtomicSig)} (t' : AuthPTag), Expr pqAtomicOps Δ t'.dom → Comp pqAtomicOps I Δ t'.cod)
    (hmkQ : ∀ {Δ : List (Ty pqAtomicSig)} (t' : AuthPTag) (e' : Expr pqAtomicOps Δ t'.dom) (ρ' : Env Δ),
      AuPrimVarBudLe cap t' (e'.eval ρ') → compQFit A Q (mkQ t' e') ρ')
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hq : AuPrimVarBudLe cap t (e.eval ρ)) :
    compQFit A Q (canonAuthPTagQuery W mkQ t e) ρ := by
  rcases t with t | t
  · cases t <;> exact hmkQ _ _ _ (fun hv => by simp [isVarAuthPTag] at hv)
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        exact hmkQ _ _ _ (fun hv => by simp [isVarAuthPTag] at hv)
    | spqrInitSend p c =>
        simp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hmkQ _ _ _ hq
        · exact ⟨hmkQ _ _ _ hq, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
        simp only [canonAuthPTagQuery]
        have hw := widenSpqrRecvDom_eval ht.2 e ρ
        have hb : AuPrimVarBudLe cap (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))
            ((CanonComp.widenSpqrRecvDom c W.spqrRecvC e).eval ρ) := fun _ => by
          change pqPrimAnsBudget (PrimQuery.spqrInitRecv _ _) ≤ cap; rw [hw]; exact hq rfl
        split_ifs with hp
        · subst hp; exact hmkQ _ _ _ hb
        · exact ⟨hmkQ _ _ _ hb, fun _ _ => trivial⟩
    | aeadEnc a m c =>
        simp only [canonAuthPTagQuery]
        have hw := widenAeadDom_eval ht.1 ht.2.1 e ρ
        have hb : AuPrimVarBudLe cap (.inr (.aeadEnc W.encA W.encM W.encC))
            ((CanonComp.widenAeadDom a m W.encA W.encM e).eval ρ) := fun _ => by
          change pqPrimAnsBudget (AuthPTag.enc (.inr (.aeadEnc W.encA W.encM W.encC)) _) ≤ cap
          rw [hw]; exact hq rfl
        split_ifs with hc
        · subst hc; exact hmkQ _ _ _ hb
        · exact ⟨hmkQ _ _ _ hb, fun _ _ => trivial⟩
    | aeadDec a c m =>
        simp only [canonAuthPTagQuery]
        have hw := widenAeadDom_eval ht.1 ht.2.1 e ρ
        have hb : AuPrimVarBudLe cap (.inr (.aeadDec W.decA W.decC W.decM))
            ((CanonComp.widenAeadDom a c W.decA W.decC e).eval ρ) := fun _ => by
          change pqPrimAnsBudget (AuthPTag.enc (.inr (.aeadDec W.decA W.decC W.decM)) _) ≤ cap
          rw [hw]; exact hq rfl
        split_ifs with hm
        · subst hm; exact hmkQ _ _ _ hb
        · exact ⟨hmkQ _ _ _ hb, fun _ _ => trivial⟩

theorem canonPrimReSamp_transfer (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit AuPrimShortY (AuPrimVarBudLe cap) c ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) AuPrimShortY
      (AuPrimVarBudLe cap) (reSampC (pqBaseSampFn w hw) (canonAuthPrimC W c)) ρ ∧
    gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) AuPrimShortY
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC W c)) ρ) ⊆
      gsupp pqAuthPrimIface AuPrimShortY (wireEval c ρ) := by
  have hU : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W AuPrimShortY AuPrimShortY g) c :=
    QueriesIn.mono (fun g hg => ⟨hg, canonGuardOK_auPrimShortY W g⟩) c hR
  refine ⟨?_, gsupp_canonPrimReSamp_subset (pqBaseSampFn w hw)
      (fun s x => (pqBaseSampFn_support_eq w hw s x).le) W AuPrimShortY AuPrimShortY c hU ρ⟩
  dsimp only [canonAuthPrimC]
  exact (compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw)
    (pqBaseSampFn_support_eq w hw) AuPrimShortY (AuPrimVarBudLe cap)
    (mapQueryComp (fun g e => canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c) ρ).mpr
    (compQFit_mapQueryComp_in
      (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g => AuthPTagInRange W g ∧ CanonGuardOK W AuPrimShortY AuPrimShortY g)
      AuPrimShortY AuPrimShortY (AuPrimVarBudLe cap) (AuPrimVarBudLe cap)
      (fun g hg e => canonAuthPTagQuery_gsupp_prim W AuPrimShortY AuPrimShortY g hg.1 hg.2 e)
      (fun g hg e ρ' hdom =>
        compQFit_canonAuthPTagQuery_varBudLe_gen W AuPrimShortY (AuPrimVarBudLe cap) cap
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ _ h => h) g hg.1 e ρ' hdom)
      c hU ρ hq)

private def AuChalShortPTag (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote) : Prop :=
  ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
    (.inl (AuthPTag.enc t x)) (authPTagAnsFwd t x y)

private theorem canonGuardOK_auSigDdhShortY (W : CanonWidths) (t : AuthPTag) :
    CanonGuardOK W (fun t' x y => AuSigDdhShortY (.inl t') x y)
      (fun t' x y => AuSigDdhShortY (.inl t') x y) t := by
  change CanonGuardOK W AuChalShortPTag AuChalShortPTag t
  rcases t with t0 | t0 <;> cases t0 <;> intro x y h <;> exact h

private theorem canonAuthSigDdhQuery_gsupp_shortY (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    GsuppLeaf AuSigDdhShortY AuSigDdhShortY (.query g e) (canonAuthSigDdhQuery W g e) := by
  intro ρ
  rcases g with t | (m | ⟨⟩)
  · exact canonAuthPTagQuery_gsupp W
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (.inl t') e')
      AuSigDdhShortY AuSigDdhShortY
      (fun t' x y => AuSigDdhShortY (.inl t') x y) (fun t' x y => AuSigDdhShortY (.inl t') x y)
      (fun t' _ _ => gsupp_query_inr_subset AuSigDdhShortY (.inl t') _)
      (fun t' _ _ y hy => mem_gsupp_query AuSigDdhShortY (.inl t') _ y hy)
      t hg (canonGuardOK_auSigDdhShortY W t) e ρ
  · intro y hy
    have h1 := gsupp_query_inr_subset AuSigDdhShortY (.inr (.inl W.sig)) (widenPBE m W.sig e |>.eval ρ) hy
    have h2 : AuSigDdhShortY (.inr (.inl m)) (e.eval ρ) y := by
      unfold AuSigDdhShortY at h1 ⊢
      change ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
        (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ)))) y at h1
      rwa [widenPBE_eval hg e ρ] at h1
    exact mem_gsupp_query AuSigDdhShortY (.inr (.inl m)) (e.eval ρ) y h2
  · exact Set.Subset.rfl

private theorem compQFit_canonAuthSigDdhQuery_varBudLe (W : CanonWidths) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuSigVarBudLe cap g (e.eval ρ)) :
    compQFit AuSigDdhShortY (AuSigVarBudLe cap) (canonAuthSigDdhQuery W g e) ρ := by
  rcases g with t | (m | ⟨⟩)
  · exact compQFit_canonAuthPTagQuery_varBudLe_gen W AuSigDdhShortY (AuSigVarBudLe cap) cap
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (.inl t') e') (fun _ _ _ h => h) t hg e ρ hq
  · exact fun hv => by simp at hv
  · exact fun hv => by simp at hv

private theorem canonSigDdhReSamp_transfer (W : CanonWidths) {w cap : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit AuSigDdhShortY (AuSigVarBudLe cap) c ρ) :
    compQFit (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) AuSigDdhShortY
      (AuSigVarBudLe cap) (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhC W c)) ρ ∧
    gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) AuSigDdhShortY
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthSigDdhC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface AuSigDdhShortY (wireEval c ρ) := by
  refine ⟨?_, ?_⟩
  · exact (compQFit_reSampC_iff (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw)
      (pqBaseSampFn_support_eq w hw) AuSigDdhShortY (AuSigVarBudLe cap)
      (canonAuthSigDdhC W c) ρ).mpr
      (compQFit_mapQueryComp_in
        (fun g e => canonAuthSigDdhQuery W g e)
        (AuthSigDdhTagInRange W) AuSigDdhShortY AuSigDdhShortY
        (AuSigVarBudLe cap) (AuSigVarBudLe cap)
        (fun g hg e => canonAuthSigDdhQuery_gsupp_shortY W g hg e)
        (fun g hg e ρ' hdom => compQFit_canonAuthSigDdhQuery_varBudLe W cap g hg e ρ' hdom)
        c hR ρ hq)
  · rw [gsupp_reSampC_eq (pqBaseSampFn w hw) (pqBaseSampFn_support_eq w hw) AuSigDdhShortY]
    exact gsupp_mapQueryComp_subset_in
      (fun g e => canonAuthSigDdhQuery W g e)
      (AuthSigDdhTagInRange W) AuSigDdhShortY AuSigDdhShortY
      (fun g hg e => canonAuthSigDdhQuery_gsupp_shortY W g hg e)
      c hR ρ

/-! ### Reachable 1-Stage & 2-Stage `GuardedQueriesWithin` under `AllGameQueriesFit n` -/

private theorem comp_queries_zero {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem guarded_inl_step {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) {α : Type}
    (P : α → Prop) (u : unifSpec.Domain)
    (k : unifSpec.Range u → OracleComp (unifSpec + wireSpec I) α)
    (ih : ∀ v, GuardedQueriesWithin I A Q (fun _ => 0) 0 (k v) ∧ (∀ r ∈ gsupp I A (k v), P r)) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= k) ∧
    (∀ r ∈ gsupp I A (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= k), P r) := by
  refine ⟨?_, fun r hr => ?_⟩
  · unfold GuardedQueriesWithin; rw [run_simulateQ_ansGuard_inl]
    simp only [WireQueriesWithin, construct_query_bind]; exact fun v => (ih v).1
  · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hr
    obtain ⟨v, -, hrv⟩ := hr; exact (ih v).2 r hrv

private theorem gsupp_map_some {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {α β : Type} (f : α → β)
    (m : OracleComp (unifSpec + wireSpec I) α) {y : β}
    (hy : y ∈ gsupp I A (f <$> m)) : ∃ x ∈ gsupp I A m, f x = y := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hy
  obtain ⟨_ | x, hx, heq⟩ := hy
  · simp at heq
  · simp only [Option.map_some, Option.some.injEq] at heq; exact ⟨x, hx, heq⟩

private theorem wireHandler_fit_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {I : Iface pqAtomicSig T} {S : Setup}
    {rIn aIn aOut out : Ty pqAtomicSig} (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I (authSpec S) (authCodec S) rIn aIn aOut out)
    (Reach : R.σ.denote → Prop) (n : ℕ)
    (hStep : ∀ s t, Reach s → ((authGame S).encQ t).length ≤ n →
      compQFit A Q R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
        (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
          Reach v.2))
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (s : R.σ.denote), Reach s → AllGameQueriesFit n oa →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s), Reach r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s hR _; simp only [simulateQ_pure, StateT.run_pure]
      exact ⟨GuardedQueriesWithin.pure 0 _, fun r hr => by cases mem_gsupp_pure hr; exact hR⟩
  | query_bind q mx ih =>
      intro s hR hFit; rcases q with u | t
      · have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + authSpec S).query (.inl u)) >>= mx)).run s) =
            liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
              fun v => (simulateQ (wireHandlerImpl R.handle) (mx v)).run s := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]; exact guarded_inl_step A Q (fun r : _ × R.σ.denote => Reach r.2) u _ fun v => ih v s hR (hFit v)
      · obtain ⟨htLen, hFitK⟩ := hFit; obtain ⟨hq, hg⟩ := hStep s t hR htLen
        have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + authSpec S).query (.inr t)) >>= mx)).run s) =
            wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) >>= fun v =>
              (simulateQ (wireHandlerImpl R.handle) (mx ((authCodec S).rdec t v.1))).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hrun]
        have hq0 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _ hq
        rw [comp_queries_zero] at hq0
        exact ⟨GuardedQueriesWithin.bind hq0 (n₂ := 0) fun v hv => (ih _ v.2 (hg v hv) (hFitK _)).1,
          fun r hr => by obtain ⟨v, hv, hrv⟩ := mem_gsupp_bind hr; exact (ih _ v.2 (hg v hv) (hFitK _)).2 r hrv⟩

private def MidReach {S : Setup} {π σ ch : Type}
    (ReachS : σ → Prop) (ReachP : π → Prop) (n : ℕ) :
    Mid (authSpec S) Bool π σ ch → Prop
  | .done _ s => ReachS s
  | .paused _ _ pv s k => ReachP pv ∧ ReachS s ∧ ∀ r, AllGameQueriesFit n (k r)

private theorem wireRun1_fit_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {I : Iface pqAtomicSig T} {S : Setup}
    {rIn ch rIn2 out : Ty pqAtomicSig} (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : TwoStageCostedReduction O I (authSpec S) (authCodec S) rIn .unit .bool ch rIn2 out)
    (ReachS : R.σ.denote → Prop) (ReachP : R.π.denote → Prop) (n : ℕ)
    (hPre : ∀ s t, ReachS s → ((authGame S).encQ t).length ≤ n →
      compQFit A Q R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
        (∀ v ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
          Sum.elim (fun p => ReachS p.2) (fun p => ReachP p.2.1 ∧ ReachS p.2.2) v))
    (dflt : Bool) (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (fuel : ℕ) (s : R.σ.denote), ReachS s → AllGameQueriesFit n oa →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRun1 R dflt oa fuel s) ∧
      (∀ m ∈ gsupp I A (wireRun1 R dflt oa fuel s), MidReach ReachS ReachP n m) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel s hR _; rw [wireRun1_pure]
      exact ⟨GuardedQueriesWithin.pure 0 _, fun m hm => by cases mem_gsupp_pure hm; exact hR⟩
  | query_bind q mx ih =>
      intro fuel s hR hFit; rcases q with u | t
      · rw [wireRun1_inl]
        exact guarded_inl_step A Q (MidReach ReachS ReachP n) u _ fun v => ih v fuel s hR (hFit v)
      · cases fuel with
        | zero => rw [wireRun1_inr_zero]; exact ⟨GuardedQueriesWithin.pure 0 _, fun m hm => by cases mem_gsupp_pure hm; exact hR⟩
        | succ fuel =>
            obtain ⟨htLen, hFitK⟩ := hFit; obtain ⟨hq, hg⟩ := hPre s t hR htLen
            rw [wireRun1_inr_succ]
            have hq0 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handlePre _ hq
            rw [comp_queries_zero] at hq0
            refine ⟨GuardedQueriesWithin.bind hq0 (n₂ := 0) fun o ho => ?_, fun m hm => ?_⟩
            · rcases o with ⟨v, s'⟩ | ⟨_, _, _⟩
              · exact (ih ((authCodec S).rdec t v) fuel s' (hg _ ho) (hFitK _)).1
              · exact GuardedQueriesWithin.pure 0 _
            · obtain ⟨o, ho, hmo⟩ := mem_gsupp_bind hm; have hgo := hg o ho
              rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
              · exact (ih ((authCodec S).rdec t v) fuel s' hgo (hFitK _)).2 m hmo
              · cases mem_gsupp_pure hmo; exact ⟨hgo.1, hgo.2, hFitK⟩

private theorem wireRunFuel_fit_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {I : Iface pqAtomicSig T} {S : Setup} {σ : Ty pqAtomicSig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (h : Comp O I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (ReachS : σ.denote → Prop) (n : ℕ)
    (hPost : ∀ s t, ReachS s → ((authGame S).encQ t).length ≤ n →
      compQFit A Q h (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
        (∀ v ∈ gsupp I A (wireEval h (.cons s (.cons ((authCodec S).qenc t) .nil))), ReachS v.2))
    (dflt : Bool) (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (fuel : ℕ) (s : σ.denote), ReachS s → AllGameQueriesFit n oa →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRunFuel h dflt oa fuel s) ∧
      (∀ r ∈ gsupp I A (wireRunFuel h dflt oa fuel s), ReachS r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel s hR _; rw [wireRunFuel_pure]
      exact ⟨GuardedQueriesWithin.pure 0 _, fun r hr => by cases mem_gsupp_pure hr; exact hR⟩
  | query_bind q mx ih =>
      intro fuel s hR hFit; rcases q with u | t
      · rw [wireRunFuel_inl]
        exact guarded_inl_step A Q (fun r : _ × σ.denote => ReachS r.2) u _ fun v => ih v fuel s hR (hFit v)
      · cases fuel with
        | zero => rw [wireRunFuel_inr_zero]; exact ⟨GuardedQueriesWithin.pure 0 _, fun r hr => by cases mem_gsupp_pure hr; exact hR⟩
        | succ fuel =>
            obtain ⟨htLen, hFitK⟩ := hFit; obtain ⟨hq, hg⟩ := hPost s t hR htLen
            rw [wireRunFuel_inr_succ]
            have hq0 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) h _ hq
            rw [comp_queries_zero] at hq0
            refine ⟨GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hq0) (n₂ := 0) fun r hr => ?_,
              fun r hr => ?_⟩
            · obtain ⟨v, hv, rfl⟩ := gsupp_map_some A _ _ hr
              exact (ih _ fuel v.2 (hg v hv) (hFitK _)).1
            · simp only [bind_map_left] at hr; obtain ⟨v, hv, hrv⟩ := mem_gsupp_bind hr
              exact (ih _ fuel v.2 (hg v hv) (hFitK _)).2 r hrv

section OneStageEngine
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

theorem oneStage_sigDdh_implAnsOK_cap {S : Setup} {rIn out : Ty pqAtomicSig}
    {w n cap : ℕ} (hw : 0 < w) (hcap : authMinAnsCap n ≤ cap)
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (hInInit : QueriesIn (AuthSigDdhTagInRange tightWidths) R0.init)
    (hInHandle : QueriesIn (AuthSigDdhTagInRange tightWidths) R0.handle)
    (hInFin : QueriesIn (AuthSigDdhTagInRange tightWidths) R0.finish)
    (sh1 : TyLev rIn)
    (hInitOK : compPostOK sigDdhArgChk sigDdhOutLev (.cons sh1 .nil) R0.init
      (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.2) (stInv R0.σ)) = true)
    (hHandleOK : compPostOK sigDdhArgChk sigDdhOutLev
      (.cons (stInv R0.σ) (.cons (authQSh S) .nil)) R0.handle
      (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.2) (stInv R0.σ)) = true)
    (hFinOK : compPostOK sigDdhArgChk sigDdhOutLev
      (.cons (stInv R0.σ) (.cons () .nil)) R0.finish (fun _ => true) = true)
    (x : rIn.denote) (hx : ValLev (n / 9) 0 0 0 0 0 rIn sh1 x)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR tightWidths R0))
        (fun _ => oa) x) := by
  set fs := pqBaseSampFn w hw
  set J := reSampI pqAuthSigAndDdhIface fs
  set Rc := reSampR fs (canonAuthSigDdhR tightWidths R0)
  let Reach : Rc.σ.denote → Prop := fun s => ValLev (n / 9) 0 0 0 0 0 R0.σ (stInv R0.σ) s
  have hInit0 : compQFit AuSigDdhShortY (AuSigVarBudLe cap) R0.init (.cons x .nil) ∧
      (∀ v ∈ gsupp pqAuthSigAndDdhIface AuSigDdhShortY (wireEval R0.init (.cons x .nil)),
        Reach v.2) := by
    obtain ⟨sc, hpost, hq, hg⟩ := compPostOK_sound rfl AuSigDdhShortY (AuSigVarBudLe cap)
      sigDdhArgChk sigDdhOutLev (L := n / 9) (M := 0) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (sigDdhArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (sigDdhOutLev_sound (Nat.zero_le _))
      (.cons (t := rIn) sh1 .nil) R0.init _ hInitOK (.cons x .nil) (envLev1 (t := rIn) hx)
    exact ⟨hq, fun v hv => valLev_of_leB R0.σ _ _ hpost v.2
      (valLev_normL (Nat.zero_le _) R0.σ sc.2 v.2 (hg v hv).2)⟩
  obtain ⟨hqInit, hgInit⟩ := canonSigDdhReSamp_transfer tightWidths hw R0.init hInInit
    (.cons x .nil) hInit0.1
  have hStep : ∀ s t, Reach s → ((authGame S).encQ t).length ≤ n →
      compQFit (I := J) AuSigDdhShortY (AuSigVarBudLe cap) Rc.handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v ∈ gsupp J AuSigDdhShortY
        (wireEval Rc.handle (.cons s (.cons ((authCodec S).qenc t) .nil))), Reach v.2) := by
    intro s t hs ht
    obtain ⟨L1, L2, L3, L4, hL, hqSh⟩ := authQSh_sound (M := 0) t ht
    obtain ⟨sc, hpost, hq0, hg0⟩ := compPostOK_sound rfl AuSigDdhShortY (AuSigVarBudLe cap)
      sigDdhArgChk sigDdhOutLev hL (sigDdhArgChk_sound le_rfl hL hcap) (sigDdhOutLev_sound hL)
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := (authCodec S).Q) (authQSh S) .nil))
      R0.handle _ hHandleOK
      (.cons s (.cons ((authCodec S).qenc t) .nil))
      (envLev2 (t₁ := R0.σ) (t₂ := (authCodec S).Q)
        (valLev_weaken_Li R0.σ (stInv R0.σ) s hs) hqSh)
    obtain ⟨hqC, hgC⟩ := canonSigDdhReSamp_transfer tightWidths hw R0.handle hInHandle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hq0
    exact ⟨hqC, fun v hv => valLev_of_leB R0.σ _ _ hpost v.2
      (valLev_normL hL R0.σ sc.2 v.2 (hg0 v (hgC hv)).2)⟩
  have hFin : ∀ s b0, Reach s →
      compQFit (I := J) AuSigDdhShortY (AuSigVarBudLe cap) Rc.finish (.cons s (.cons b0 .nil)) := by
    intro s b0 hs
    obtain ⟨_, _, hq0, _⟩ := compPostOK_sound rfl AuSigDdhShortY (AuSigVarBudLe cap)
      sigDdhArgChk sigDdhOutLev (L := n / 9) (M := 0) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (sigDdhArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (sigDdhOutLev_sound (Nat.zero_le _))
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := .bool) () .nil)) R0.finish _ hFinOK
      (.cons s (.cons b0 .nil)) (envLev2 (t₁ := R0.σ) (t₂ := .bool) (s₂ := ()) hs trivial)
    exact (canonSigDdhReSamp_transfer tightWidths hw R0.finish hInFin
      (.cons s (.cons b0 .nil)) hq0).1
  have hQW : GuardedQueriesWithin J AuSigDdhShortY
      (AuSigVarBudLe cap) (fun _ => 0) 0 (wireRedR Rc (fun _ => oa) x) := by
    unfold wireRedR wireRed
    have hqI := wireEval_queriesWithin (I := J) AuSigDdhShortY
      (AuSigVarBudLe cap) (fun _ => 0) (fun _ => 0) Rc.init (.cons x .nil) hqInit
    rw [comp_queries_zero] at hqI
    refine GuardedQueriesWithin.bind hqI (n₂ := 0) fun p hp => ?_
    have hpR : Reach p.2 := hInit0.2 p (hgInit hp)
    obtain ⟨hqH, hgH⟩ := wireHandler_fit_queriesWithin (I := J) AuSigDdhShortY
      (AuSigVarBudLe cap) Rc Reach n hStep oa p.2 hpR hFit
    refine GuardedQueriesWithin.bind hqH (n₂ := 0) fun q hq => ?_
    have hqF := wireEval_queriesWithin (I := J) AuSigDdhShortY
      (AuSigVarBudLe cap) (fun _ => 0) (fun _ => 0)
      Rc.finish (.cons q.2 (.cons q.1 .nil)) (hFin q.2 q.1 (hgH q hq))
    rwa [comp_queries_zero] at hqF
  exact implAnsOK_of_shortQ J (auSigDdhRestrictImpl w hw)
    AuSigDdhShortY (reSampAns fs (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
    (AuSigVarBudLe cap) (auSigDdhRestrictImpl_shortY hw)
    (fun g x0 y hQ hS => by
      rcases g with t | u
      · exact auAuthSigDdhCapG_of_shortAnsAt (.inl t) x0 y hS (fun ht => hQ ht)
      · exact auAuthSigDdhCapG_of_shortAnsAt (.inr u) x0 y hS (fun ht => hQ ht))
    _ hQW

end OneStageEngine

theorem twoStage_prim_implAnsOK_cap {S : Setup} {rIn ch rIn2 out : Ty pqAtomicSig}
    {w n cap M qFuel : ℕ} (hw : 0 < w) (hcap : authMinAnsCap n ≤ cap)
    (R0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      rIn .unit .bool ch rIn2 out)
    (hInR : RedQueriesIn2 (AuthPTagInRange tightWidths) R0)
    (sh1 : TyLev rIn) (sh2 : TyLev rIn2)
    (hInitOK : compPostOK ptagArgChk ptagOutLev (.cons sh1 .nil) R0.init
      (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.2) (stInv R0.σ)) = true)
    (hPreOK : compPostOK ptagArgChk ptagOutLev (.cons (stInv R0.σ) (.cons (authQSh S) .nil))
      R0.handlePre
      (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.1.2) (stInv R0.σ) &&
                tyLevLeB R0.π (tyLevNormL R0.π p.2.2.1) (stInv R0.π) &&
                tyLevLeB R0.σ (tyLevNormL R0.σ p.2.2.2) (stInv R0.σ)) = true)
    (hCdOK : compPostOK ptagArgChk ptagOutLev (.cons (stInv R0.σ) (.cons () .nil)) R0.chDone
      (fun _ => true) = true)
    (hResOK : compPostOK ptagArgChk ptagOutLev
      (.cons (stInv R0.σ) (.cons (stInv R0.π) (.cons sh2 .nil))) R0.resume
      (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.2) (stInv R0.σ)) = true)
    (hPostOK : compPostOK ptagArgChk ptagOutLev (.cons (stInv R0.σ) (.cons (authQSh S) .nil))
      R0.handlePost (fun p => tyLevLeB R0.σ (tyLevNormL R0.σ p.2) (stInv R0.σ)) = true)
    (hFinOK : compPostOK ptagArgChk ptagOutLev
      (.cons (stInv R0.σ) (.cons () (.cons sh2 .nil))) R0.finish (fun _ => true) = true)
    (x₁ : rIn.denote) (hx₁ : ValLev (n / 9) M 0 0 0 0 rIn sh1 x₁)
    (x₂ : rIn2.denote) (hx₂ : ValLev (n / 9) M 0 0 0 0 rIn2 sh2 x₂)
    (dflt : Bool) {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (auPrimRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
      (wireEval1 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
        (fun _ => oa) x₁ qFuel dflt) ∧
    (∀ (cm : PrimMid2 S w hw R0), cm ∈ support (simulateQ (auPrimRestrictImpl w hw)
        (wireEval1 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
          (fun _ => oa) x₁ qFuel dflt)) →
      ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
        (auPrimRestrictImpl w hw)
        (reSampAns (pqBaseSampFn w hw)
          (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
        (wireEval2 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
          cm.2 x₂ qFuel dflt)) := by
  let fp := pqBaseSampFn w hw
  let J := reSampI pqAuthPrimIface fp
  let Rc := reSampR2 fp (canonAuthPrimR2 tightWidths R0)
  let ReachS : Rc.σ.denote → Prop := fun s => ValLev (n / 9) M 0 0 0 0 R0.σ (stInv R0.σ) s
  let ReachP : Rc.π.denote → Prop := fun pv => ValLev (n / 9) M 0 0 0 0 R0.π (stInv R0.π) pv
  have hInit0 : compQFit AuPrimShortY (AuPrimVarBudLe cap) R0.init (.cons x₁ .nil) ∧
      (∀ v ∈ gsupp pqAuthPrimIface AuPrimShortY (wireEval R0.init (.cons x₁ .nil)),
        ReachS v.2) := by
    obtain ⟨sc, hpost, hq, hg⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev (L := n / 9) (M := M) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (ptagArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (ptagOutLev_sound (Nat.zero_le _))
      (.cons (t := rIn) sh1 .nil) R0.init _ hInitOK (.cons x₁ .nil) (envLev1 (t := rIn) hx₁)
    exact ⟨hq, fun v hv => valLev_of_leB R0.σ _ _ hpost v.2
      (valLev_normL (Nat.zero_le _) R0.σ sc.2 v.2 (hg v hv).2)⟩
  obtain ⟨hqInit, hgInit⟩ := canonPrimReSamp_transfer tightWidths hw R0.init hInR.init
    (.cons x₁ .nil) hInit0.1
  have hPre : ∀ s t, ReachS s → ((authGame S).encQ t).length ≤ n →
      compQFit (I := J) AuPrimShortY (AuPrimVarBudLe cap) Rc.handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v ∈ gsupp J AuPrimShortY
        (wireEval Rc.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Sum.elim (fun p => ReachS p.2) (fun p => ReachP p.2.1 ∧ ReachS p.2.2) v) := by
    intro s t hs ht
    obtain ⟨L1, L2, L3, L4, hL, hqSh⟩ := authQSh_sound (M := M) t ht
    obtain ⟨sc, hpost, hq0, hg0⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev hL (ptagArgChk_sound le_rfl hL hcap) (ptagOutLev_sound hL)
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := (authCodec S).Q) (authQSh S) .nil))
      R0.handlePre _ hPreOK
      (.cons s (.cons ((authCodec S).qenc t) .nil))
      (envLev2 (t₁ := R0.σ) (t₂ := (authCodec S).Q)
        (valLev_weaken_Li R0.σ (stInv R0.σ) s hs) hqSh)
    simp only [Bool.and_eq_true] at hpost
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hpost
    obtain ⟨hqC, hgC⟩ := canonPrimReSamp_transfer tightWidths hw R0.handlePre hInR.handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hq0
    refine ⟨hqC, fun v hv => ?_⟩
    have hv0 := hg0 v (hgC hv)
    rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
    · exact valLev_of_leB R0.σ _ _ hp1 s' (valLev_normL hL R0.σ sc.1.2 s' hv0.2)
    · exact ⟨valLev_of_leB R0.π _ _ hp2 pv (valLev_normL hL R0.π sc.2.2.1 pv hv0.2.1),
        valLev_of_leB R0.σ _ _ hp3 s' (valLev_normL hL R0.σ sc.2.2.2 s' hv0.2.2)⟩
  have hCd : ∀ s b0, ReachS s →
      compQFit (I := J) AuPrimShortY (AuPrimVarBudLe cap) Rc.chDone (.cons s (.cons b0 .nil)) := by
    intro s b0 hs
    obtain ⟨_, _, hq0, _⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev (L := n / 9) (M := M) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (ptagArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (ptagOutLev_sound (Nat.zero_le _))
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := .bool) () .nil)) R0.chDone _ hCdOK
      (.cons s (.cons b0 .nil)) (envLev2 (t₁ := R0.σ) (t₂ := .bool) (s₂ := ()) hs trivial)
    exact (canonPrimReSamp_transfer tightWidths hw R0.chDone hInR.chDone
      (.cons s (.cons b0 .nil)) hq0).1
  have hRes : ∀ s pv, ReachP pv → ReachS s →
      compQFit (I := J) AuPrimShortY (AuPrimVarBudLe cap) Rc.resume
        (.cons s (.cons pv (.cons x₂ .nil))) ∧
      (∀ v ∈ gsupp J AuPrimShortY (wireEval Rc.resume (.cons s (.cons pv (.cons x₂ .nil)))),
        ReachS v.2) := by
    intro s pv hpv hs
    obtain ⟨sc, hpost, hq0, hg0⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev (L := n / 9) (M := M) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (ptagArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (ptagOutLev_sound (Nat.zero_le _))
      (.cons (t := R0.σ) (stInv R0.σ)
        (.cons (t := R0.π) (stInv R0.π) (.cons (t := rIn2) sh2 .nil)))
      R0.resume _ hResOK
      (.cons s (.cons pv (.cons x₂ .nil)))
      (envLev3 (t₁ := R0.σ) (t₂ := R0.π) (t₃ := rIn2) hs hpv hx₂)
    obtain ⟨hqC, hgC⟩ := canonPrimReSamp_transfer tightWidths hw R0.resume hInR.resume
      (.cons s (.cons pv (.cons x₂ .nil))) hq0
    exact ⟨hqC, fun v hv => valLev_of_leB R0.σ _ _ hpost v.2
      (valLev_normL (Nat.zero_le _) R0.σ sc.2 v.2 (hg0 v (hgC hv)).2)⟩
  have hPost : ∀ s t, ReachS s → ((authGame S).encQ t).length ≤ n →
      compQFit (I := J) AuPrimShortY (AuPrimVarBudLe cap) Rc.handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v ∈ gsupp J AuPrimShortY
        (wireEval Rc.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))), ReachS v.2) := by
    intro s t hs ht
    obtain ⟨L1, L2, L3, L4, hL, hqSh⟩ := authQSh_sound (M := M) t ht
    obtain ⟨sc, hpost, hq0, hg0⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev hL (ptagArgChk_sound le_rfl hL hcap) (ptagOutLev_sound hL)
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := (authCodec S).Q) (authQSh S) .nil))
      R0.handlePost _ hPostOK
      (.cons s (.cons ((authCodec S).qenc t) .nil))
      (envLev2 (t₁ := R0.σ) (t₂ := (authCodec S).Q)
        (valLev_weaken_Li R0.σ (stInv R0.σ) s hs) hqSh)
    obtain ⟨hqC, hgC⟩ := canonPrimReSamp_transfer tightWidths hw R0.handlePost hInR.handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hq0
    exact ⟨hqC, fun v hv => valLev_of_leB R0.σ _ _ hpost v.2
      (valLev_normL hL R0.σ sc.2 v.2 (hg0 v (hgC hv)).2)⟩
  have hFin : ∀ s b0, ReachS s →
      GuardedQueriesWithin J AuPrimShortY (AuPrimVarBudLe cap) (fun _ => 0) 0
        (wireEval Rc.finish (.cons s (.cons b0 (.cons x₂ .nil)))) := by
    intro s b0 hs
    obtain ⟨_, _, hq0, _⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe cap)
      ptagArgChk ptagOutLev (L := n / 9) (M := M) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (Nat.zero_le _) (ptagArgChk_sound le_rfl (Nat.zero_le _) hcap)
      (ptagOutLev_sound (Nat.zero_le _))
      (.cons (t := R0.σ) (stInv R0.σ) (.cons (t := .bool) () (.cons (t := rIn2) sh2 .nil)))
      R0.finish _ hFinOK
      (.cons s (.cons b0 (.cons x₂ .nil)))
      (envLev3 (t₁ := R0.σ) (t₂ := .bool) (t₃ := rIn2) (s₂ := ()) hs trivial hx₂)
    have hqC := (canonPrimReSamp_transfer tightWidths hw R0.finish hInR.finish
      (.cons s (.cons b0 (.cons x₂ .nil))) hq0).1
    have hqW := wireEval_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap)
      (fun _ => 0) (fun _ => 0) Rc.finish (.cons s (.cons b0 (.cons x₂ .nil))) hqC
    rwa [comp_queries_zero] at hqW
  have hStage1 : GuardedQueriesWithin J AuPrimShortY (AuPrimVarBudLe cap) (fun _ => 0) 0
      (wireEval1 Rc (fun _ => oa) x₁ qFuel dflt) ∧
      (∀ cm ∈ gsupp J AuPrimShortY (wireEval1 Rc (fun _ => oa) x₁ qFuel dflt),
        MidReach ReachS ReachP n cm.2) := by
    unfold wireEval1
    have hqI := wireEval_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap)
      (fun _ => 0) (fun _ => 0) Rc.init (.cons x₁ .nil) hqInit
    rw [comp_queries_zero] at hqI
    refine ⟨GuardedQueriesWithin.bind hqI (n₂ := 0) fun p hp => ?_, fun cm hcm => ?_⟩
    · have hpR : ReachS p.2 := hInit0.2 p (hgInit hp)
      obtain ⟨hqR1, hgR1⟩ := wireRun1_fit_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap)
        Rc ReachS ReachP n hPre dflt oa qFuel p.2 hpR hFit
      refine GuardedQueriesWithin.bind hqR1 (n₂ := 0) fun m hm => ?_
      have hmR := hgR1 m hm
      rcases m with ⟨b0, s'⟩ | ⟨_, _, _, _, _⟩
      · have hqCD := wireEval_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap)
          (fun _ => 0) (fun _ => 0) Rc.chDone (.cons s' (.cons b0 .nil)) (hCd s' b0 hmR)
        rw [comp_queries_zero] at hqCD
        exact GuardedQueriesWithin.bind hqCD (n₂ := 0) fun _ _ => GuardedQueriesWithin.pure 0 _
      · exact GuardedQueriesWithin.pure 0 _
    · obtain ⟨p, hp, hcm1⟩ := mem_gsupp_bind hcm
      obtain ⟨m, hm, hcm2⟩ := mem_gsupp_bind hcm1
      have hpR : ReachS p.2 := hInit0.2 p (hgInit hp)
      have hmR : MidReach ReachS ReachP n m :=
        (wireRun1_fit_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap) Rc ReachS ReachP n
          hPre dflt oa qFuel p.2 hpR hFit).2 m hm
      rcases m with ⟨b0, s'⟩ | ⟨_, _, _, _, _⟩
      · obtain ⟨_, _, hcm3⟩ := mem_gsupp_bind hcm2
        cases mem_gsupp_pure hcm3
        exact hmR
      · cases mem_gsupp_pure hcm2
        exact hmR
  refine ⟨implAnsOK_of_shortQ J (auPrimRestrictImpl w hw) AuPrimShortY
    (reSampAns fp (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
    (AuPrimVarBudLe cap) (auPrimRestrictImpl_shortY hw)
    (fun t x y hQ hS => auPTagCapG_of_shortAnsAt t x y hS (fun ht => hQ ht)) _ hStage1.1,
    fun cm hcmSup => ?_⟩
  have hcmG : cm ∈ gsupp J AuPrimShortY (wireEval1 Rc (fun _ => oa) x₁ qFuel dflt) :=
    support_simulateQ_subset_gsupp J (auPrimRestrictImpl w hw) AuPrimShortY
      (auPrimRestrictImpl_shortY hw) _ hcmSup
  have hmR : MidReach ReachS ReachP n cm.2 := hStage1.2 cm hcmG
  refine implAnsOK_of_shortQ (rem := 0) J (auPrimRestrictImpl w hw) AuPrimShortY
    (reSampAns fp (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
    (AuPrimVarBudLe cap) (auPrimRestrictImpl_shortY hw)
    (fun t x y hQ hS => auPTagCapG_of_shortAnsAt t x y hS (fun ht => hQ ht)) _ ?_
  rcases cm with ⟨ch0, ⟨b0, s⟩ | ⟨t, c0, pv, s, k⟩⟩
  · simp only [wireEval2, pure_bind]
    exact hFin s b0 hmR
  · obtain ⟨hpv, hs, hk⟩ := hmR
    simp only [wireEval2]
    obtain ⟨hqRes, hgRes⟩ := hRes s pv hpv hs
    have hqRes0 := wireEval_queriesWithin (I := J) AuPrimShortY (AuPrimVarBudLe cap)
      (fun _ => 0) (fun _ => 0) Rc.resume (.cons s (.cons pv (.cons x₂ .nil))) hqRes
    rw [comp_queries_zero] at hqRes0
    refine GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hqRes0) (n₂ := 0) fun v hv => ?_
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hv
    obtain ⟨_ | v0, ho, heq⟩ := hv
    · simp at heq
    · simp only [Option.map_some, Option.some.injEq] at heq; subst heq
      obtain ⟨hqPost, hgPost⟩ := wireRunFuel_fit_queriesWithin (I := J) AuPrimShortY
        (AuPrimVarBudLe cap) Rc.handlePost ReachS n hPost dflt (k ((authCodec S).rdec t v0.1))
        qFuel v0.2 (hgRes v0 ho) (hk _)
      exact GuardedQueriesWithin.bind hqPost (n₂ := 0) fun q hq => hFin q.2 q.1 (hgPost q hq)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound
